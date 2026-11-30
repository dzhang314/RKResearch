module
public import ERK12LatestClockProjectionRange
public import ERK12LatestPaidProjection

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11BudgetFive
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- A strict paid compression represented inside the original
coordinates. The range is exactly the coordinate space on kept,
with all original living coordinate products and h-pools unchanged.
The advance and clock fields are literal linear descent data. -/
structure PhysicalPaidRetraction
    (A : Matrix (Fin s) (Fin s) K) (b c h : Fin s→K) where
  kept : Finset (Fin s)
  project : (Fin s→K)→ₗ[K] (Fin s→K)
  support : ∀ v i,i∉kept → project v i=0
  fixed : ∀ v, (∀ i∉kept,v i=0) → project v=v
  chronological : ∀ v i,(∀ j : Fin s,j ≤ i → v j=0) → project v i=0
  weight : ∀ v,diag b (project v)=diag b v
  pool : ∀ v a,clockCharge h c (project v) a=clockCharge h c v a
  clock : ∀ v,project (diag c v)=diag c (project v)
  advance : ∀ v,project (mat A (project v))=project (mat A v)

variable {A : Matrix (Fin s) (Fin s) K} {b c h : Fin s→K}

def PhysicalPaidRetraction.identity (A : Matrix (Fin s) (Fin s) K) (b c h : Fin s→K) :
    PhysicalPaidRetraction A b c h where
  kept := Finset.univ
  project := LinearMap.id
  support := fun _ i hi => (hi (Finset.mem_univ i)).elim
  fixed := fun _ _ => rfl
  chronological := fun _ i earlier => earlier i le_rfl
  weight := fun _ => rfl
  pool := fun _ _ => rfl
  clock := fun _ => rfl
  advance := fun _ => rfl

theorem PhysicalPaidRetraction.living_kept (Q : PhysicalPaidRetraction A b c h)
    {i : Fin s} (live : b i≠0) : i∈Q.kept := by
  by_contra absent
  classical
  let v : Fin s→K := Pi.single i 1
  have e : b i*Q.project v i=b i*v i := congrFun (Q.weight v) i
  rw [Q.support v i absent,mul_zero,show v i=1 from by simp [v],mul_one] at e
  exact live e.symm

theorem PhysicalPaidRetraction.idempotent (Q : PhysicalPaidRetraction A b c h) (v : Fin s→K) :
    Q.project (Q.project v)=Q.project v :=
  Q.fixed _ (Q.support v)

/-- Keep the true original operator between the projection and the
inclusion of its supported range. No new ordinary tableau is used. -/
abbrev PhysicalPaidRetraction.reduced (Q : PhysicalPaidRetraction A b c h) :=
  Q.project.comp ((mat A).comp Q.project)

theorem PhysicalPaidRetraction.reduced_strict (Q : PhysicalPaidRetraction A b c h)
    (ha : ∀ i j,i≤j→A i j=0) : Causal (Equiv.refl _) Q.reduced := by
  intro i v earlier
  change Q.project (mat A (Q.project v)) i=0
  apply Q.chronological
  intro j ji
  apply causal_mat ha j _
  intro k kj
  apply Q.chronological
  intro l lk
  have s1 : (l : ℕ) ≤ (k : ℕ) := lk
  have s2 : (k : ℕ) < (j : ℕ) := kj
  have s3 : (j : ℕ) ≤ (i : ℕ) := ji
  exact earlier l (by change (l : ℕ)<(i : ℕ);omega)

theorem PhysicalPaidRetraction.paid_word (Q : PhysicalPaidRetraction A b c h)
    (word : List Bool) (v : Fin s→K) :
    Q.project (paidStageWord (mat A) (diag c) word v)=
      paidStageWord Q.reduced (diag c) word (Q.project v) := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    cases head
    · rw [paidStageWord,paidStageWord,LinearMap.comp_apply,LinearMap.comp_apply,Q.clock,ih]
    · rw [paidStageWord,paidStageWord,LinearMap.comp_apply,LinearMap.comp_apply,←ih]
      change Q.project (mat A (paidStageWord (mat A) (diag c) tail v))=
        Q.project (mat A (Q.project (Q.project (paidStageWord (mat A) (diag c) tail v))))
      rw [Q.idempotent,Q.advance]

def PhysicalPaidRetraction.nextKept (Q : PhysicalPaidRetraction A b c h)
    (S : Finset (Fin s)) : Finset (Fin s) := Q.kept ∩ latestRetainedRows S c h

theorem projection_support_on_superset {T S : Finset (Fin s)} (inc : S⊆T)
    {v : Fin s→K} (support : ∀ i∉T,v i=0) (i : Fin s) (off : i∉T) :
    latestClockProjection S c h v i=0 := by
  have notMask : i∉S := fun yes=>off (inc yes)
  simp [latestClockProjection_at,notMask,support i off]

theorem PhysicalPaidRetraction.next_kept_decreases (Q : PhysicalPaidRetraction A b c h)
    {S : Finset (Fin s)} (inc : S⊆Q.kept)
    (nontrivial : (latestClockProjection S c h).ker≠⊥) :
    (Q.nextKept S).card<Q.kept.card := by
  classical
  have small := latestClockProjection_strictly_fewer_if_nontrivial S c h nontrivial
  apply Finset.card_lt_card
  apply lt_of_le_of_ne (Finset.inter_subset_left : Q.nextKept S⊆Q.kept)
  intro eq
  have full : latestRetainedRows S c h=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_cases chosen : i∈S
    · have there : i∈Q.kept ∩ latestRetainedRows S c h := by
        rw [eq]
        exact inc chosen
      exact (Finset.mem_inter.mp there).2
    · exact mem_latestRetainedRows.mpr (Or.inl chosen)
  rw [full,Finset.card_univ,Fintype.card_fin] at small
  exact (lt_irrefl _ small)

/-- A new raw mask is folded inside the already-supported original
coordinate range. Only the intersection of the new kernel and the
current range must be stable under the current advance. -/
def PhysicalPaidRetraction.fold (Q : PhysicalPaidRetraction A b c h)
    (S : Finset (Fin s)) (inc : S⊆Q.kept) (raw : ∀ i∈S,b i=0)
    (advance_local : ∀ v, (∀ i∉Q.kept,v i=0) → latestClockProjection S c h v=0 →
      latestClockProjection S c h (Q.project (mat A v))=0) :
    PhysicalPaidRetraction A b c h := by
  let p := latestClockProjection S c h
  refine ⟨Q.nextKept S,p.comp Q.project,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v i off
    change p (Q.project v) i=0
    by_cases inOld : i∈Q.kept
    · have im : p (Q.project v)∈p.range := ⟨Q.project v,rfl⟩
      apply (latestClockProjection_range_iff S c h _).mp im i
      exact fun kept=>off (Finset.mem_inter.mpr ⟨inOld,kept⟩)
    · exact projection_support_on_superset inc (Q.support v) i inOld
  · intro v only
    have old : Q.project v=v :=
      Q.fixed v (fun i absent=>only i (fun hh=>absent (Finset.mem_inter.mp hh).1))
    have range : v∈p.range := (latestClockProjection_range_iff S c h v).mpr
      (fun i absent=>only i (fun hh=>absent (Finset.mem_inter.mp hh).2))
    change p (Q.project v)=v
    rw [old]
    obtain ⟨w,rfl⟩ := range
    exact latestClockProjection_idempotent S c h w
  · intro v i earlier
    change latestClockProjection S c h (Q.project v) i=0
    apply latestClockProjection_preserves_chronological_zero
    intro j ji
    exact Q.chronological v j (fun k kj=>earlier k (kj.trans ji))
  · intro v
    change diag b (latestClockProjection S c h (Q.project v))=diag b v
    rw [latestClockProjection_preserves_weight_product _ _ _ _ _ raw,Q.weight]
  · intro v a
    change clockCharge h c (latestClockProjection S c h (Q.project v)) a=_
    rw [latestClockProjection_preserves_full_pools,Q.pool]
  · intro v
    change latestClockProjection S c h (Q.project (diag c v))=
      diag c (latestClockProjection S c h (Q.project v))
    rw [Q.clock,latestClockProjection_commutes_clock]
  · intro v
    let u := Q.project v
    let d := u-p u
    have oldD (i : Fin s) (out : i∉Q.kept) : d i=0 := by
      change Q.project v i-latestClockProjection S c h (Q.project v) i=0
      rw [Q.support _ _ out,projection_support_on_superset inc (Q.support v) i out,sub_self]
    have d0 : p d=0 := by
      change p (u-p u)=0
      rw [map_sub,latestClockProjection_idempotent,sub_self]
    have new := advance_local d oldD d0
    change p (Q.project (mat A (u-p u)))=0 at new
    simp only [map_sub,sub_eq_zero] at new
    change p (Q.project (mat A (p (Q.project v))))=p (Q.project (mat A v))
    rw [←Q.advance v]
    exact new.symm

#print axioms PhysicalPaidRetraction.paid_word
#print axioms PhysicalPaidRetraction.reduced_strict
#print axioms PhysicalPaidRetraction.next_kept_decreases
#print axioms PhysicalPaidRetraction.fold

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
