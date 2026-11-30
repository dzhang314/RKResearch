module
public import ERK12LatestClockProjectionKernel
public import RKCert.ReviewedNative.CausalStage

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11BudgetFive
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- A projected operator on the original coordinate space. The
finite physical support can be compressed separately. This is a
linear paid quotient, not a new rooted-order tableau. -/
def latestReducedAdvance (S : Finset (Fin s)) (c h : Fin s→K) (A : Matrix (Fin s) (Fin s) K) :
    (Fin s→K)→ₗ[K] (Fin s→K) :=
  (latestClockProjection S c h).comp ((mat A).comp (latestClockProjection S c h))

theorem latestReducedAdvance_causal (S : Finset (Fin s)) (c h : Fin s→K)
    {A : Matrix (Fin s) (Fin s) K} (ha : ∀ i j,i≤j→A i j=0) :
    Causal (Equiv.refl _) (latestReducedAdvance S c h A) := by
  intro i v earlier
  change latestClockProjection S c h (mat A (latestClockProjection S c h v)) i=0
  apply latestClockProjection_preserves_chronological_zero
  intro j ji
  apply causal_mat ha j _
  intro k kj
  apply latestClockProjection_preserves_chronological_zero
  intro l lk
  have e : (l : ℕ) ≤ (k : ℕ) := lk
  have f : (k : ℕ) < (j : ℕ) := kj
  have g : (j : ℕ) ≤ (i : ℕ) := ji
  exact earlier l (by change (l : ℕ)<(i : ℕ);omega)

/-- True advance intertwining once the actual projection kernel is
A-invariant. No statement about multiplication of rooted columns
or about ordinary order is inferred from linear descent. -/
theorem latestReducedAdvance_intertwines (S : Finset (Fin s)) (c h : Fin s→K)
    (A : Matrix (Fin s) (Fin s) K)
    (stable : (latestClockProjection S c h).ker.map (mat A)≤(latestClockProjection S c h).ker)
    (v : Fin s→K) :
    latestClockProjection S c h (mat A v)=
      latestReducedAdvance S c h A (latestClockProjection S c h v) := by
  let p := latestClockProjection S c h
  have difference : v-p v∈p.ker := by
    change p (v-p v)=0
    rw [map_sub,show p (p v)=p v from latestClockProjection_idempotent S c h v,sub_self]
  have advanced : mat A (v-p v)∈p.ker := stable (Submodule.mem_map_of_mem difference)
  change p (mat A (v-p v))=0 at advanced
  rw [map_sub,map_sub,sub_eq_zero] at advanced
  change p (mat A v)=p (mat A (p (p v)))
  rw [show p (p v)=p v from latestClockProjection_idempotent S c h v]
  exact advanced

/-- A paid linear word: true appends an A-advance, false the actual
clock. A projected original constant is supplied explicitly. -/
def paidStageWord (M D : (Fin s→K)→ₗ[K] (Fin s→K)) : List Bool→
    (Fin s→K)→ₗ[K] (Fin s→K)
  | [] => LinearMap.id
  | true::tail => M.comp (paidStageWord M D tail)
  | false::tail => D.comp (paidStageWord M D tail)

theorem latestPaidStageWord_intertwines (S : Finset (Fin s)) (c h : Fin s→K)
    (A : Matrix (Fin s) (Fin s) K)
    (stable : (latestClockProjection S c h).ker.map (mat A)≤(latestClockProjection S c h).ker)
    (word : List Bool) (v : Fin s→K) :
    latestClockProjection S c h (paidStageWord (mat A) (diag c) word v)=
      paidStageWord (latestReducedAdvance S c h A) (diag c) word (latestClockProjection S c h v) := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    cases head
    · rw [paidStageWord,paidStageWord,LinearMap.comp_apply,LinearMap.comp_apply,
        latestClockProjection_commutes_clock,ih]
    · rw [paidStageWord,paidStageWord,LinearMap.comp_apply,LinearMap.comp_apply,
        latestReducedAdvance_intertwines S c h A stable,ih]

theorem latestClockProjection_preserves_h_moments (S : Finset (Fin s)) (c h v : Fin s→K) (k : ℕ) :
    clockMoment h c (latestClockProjection S c h v) k=clockMoment h c v k := by
  classical
  have same : allPoolSites h c (latestClockProjection S c h v)=allPoolSites h c v := by
    simp only [allPoolSites,latestClockProjection_preserves_full_pools]
  rw [allPoolMoment_grouped,allPoolMoment_grouped,same]
  apply Finset.sum_congr rfl
  intro z _
  rw [latestClockProjection_preserves_full_pools]

#print axioms latestReducedAdvance_causal
#print axioms latestReducedAdvance_intertwines
#print axioms latestPaidStageWord_intertwines
#print axioms latestClockProjection_preserves_h_moments

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
