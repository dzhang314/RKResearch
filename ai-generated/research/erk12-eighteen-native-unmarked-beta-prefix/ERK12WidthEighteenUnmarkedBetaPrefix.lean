module
public import ERK12WidthEighteenProtectedSuccessors
public import RKCert.ReviewedNative.ERKWeightedNativeMoments

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Reverse RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {s n : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- The reflected clock restricts to precisely the original physical
clock, since the forward matrix is literally strict. -/
theorem beta_prefix_reflectedClock (ha : ∀ i j,i≤j→A i j=0) (hk : n≤s)
    (i : Fin n) : reflectedClock (prefixMatrix A hk) i=reflectedClock A (Fin.castLE hk i) := by
  have z := congrFun (prefix_mulVec ha hk (1:Fin s→K)) i
  change nodes (prefixMatrix A hk) i=nodes A (Fin.castLE hk i) at z
  change (1:K)-nodes (prefixMatrix A hk) i=1-nodes A (Fin.castLE hk i)
  rw [z]

/-- Suffix-zero output discards neither a used physical transpose input
nor an actual clock. This is an exact restriction for every seed. -/
theorem beta_seed_prefix_of_suffix_zero (ha : ∀ i j,i≤j→A i j=0) (hk : n≤s)
    (tail : ∀ i : Fin s, n ≤ (i : ℕ) →b i=0) (m k : ℕ) :
    betaSeed (prefixMatrix A hk) (b∘Fin.castLE hk) m k =
      betaSeed A b m k ∘ Fin.castLE hk := by
  have w (j : ℕ) (i : Fin n) :
      reflectedStageWeight (prefixMatrix A hk) (b∘Fin.castLE hk) j i =
        reflectedStageWeight A b j (Fin.castLE hk i) := by
    simp only [reflectedStageWeight,Function.comp_apply,beta_prefix_reflectedClock ha hk]
  have av (i : Fin n) :
      mat (prefixMatrix A hk).transpose
          (reflectedStageWeight (prefixMatrix A hk) (b∘Fin.castLE hk) k) i =
        mat A.transpose (reflectedStageWeight A b k) (Fin.castLE hk i) := by
    change (∑ j : Fin n,A (Fin.castLE hk j) (Fin.castLE hk i) *
        reflectedStageWeight (prefixMatrix A hk) (b∘Fin.castLE hk) k j)=
      ∑ j : Fin s,A j (Fin.castLE hk i)*reflectedStageWeight A b k j
    simp only [w]
    refine sum_prefix_zero_tail hk
      (fun j : Fin s=>A j (Fin.castLE hk i)*reflectedStageWeight A b k j) ?_
    intro j late
    simp only [reflectedStageWeight,tail j late,zero_mul,mul_zero]
  funext i
  simp only [betaSeed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,av,w]

theorem beta_seed_zero_on_cut_suffix (ha : ∀ i j,i≤j→A i j=0)
    (tail : ∀ i : Fin s, n ≤ (i : ℕ) →b i=0) (m k : ℕ) :
    ∀ i : Fin s, n ≤ (i : ℕ) →betaSeed A b m k i=0 := by
  intro i late
  have av : mat A.transpose (reflectedStageWeight A b k) i=0 := by
    apply transpose_tail_zero (t:=i) ha _ le_rfl
    intro j later
    have lee : n ≤ (j : ℕ) := late.trans (show i.val≤j.val from later.le)
    simp only [reflectedStageWeight,tail j lee,zero_mul]
  simp only [betaSeed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,av,mul_zero,zero_sub,
    reflectedStageWeight,tail i late,zero_mul,neg_zero]

/-- The pullback through a literal prefix preserves all numerical
active labels of a vector supported in that prefix, including clock
zero and repeated physical reads. -/
theorem beta_weightedSites_prefix_eq (ha : ∀ i j,i≤j→A i j=0) (hk : n≤s)
    (v : Fin s→K) (tail : ∀ i : Fin s, n ≤ (i : ℕ) →v i=0) :
    weightedSites (reflectedClock (prefixMatrix A hk)) (v∘Fin.castLE hk)=
      weightedSites (reflectedClock A) v := by
  ext x
  simp only [mem_weightedSites]
  constructor
  · rintro ⟨i,ni,eq⟩
    exact ⟨Fin.castLE hk i,ni,(beta_prefix_reflectedClock ha hk i).symm.trans eq⟩
  · rintro ⟨i,ni,eq⟩
    have less : i.val<n := lt_of_not_ge (fun late=>ni (tail i late))
    let j : Fin n := ⟨i.val,less⟩
    have e : Fin.castLE hk j=i := Fin.ext rfl
    refine ⟨j,?_,?_⟩
    · simpa only [Function.comp_apply,e] using ni
    · rwa [beta_prefix_reflectedClock ha hk j,e]

end
end RKResearch.Certified.Graded.WeightedNative

namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse WeightedNative RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev betaPrefixLength : 16≤18 := by decide
abbrev betaPrefixMatrix (A : Matrix (Fin 18) (Fin 18) K) :=
  prefixMatrix A betaPrefixLength
abbrev betaPrefixWeight (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  (mat A.transpose b)∘Fin.castLE betaPrefixLength

theorem actual_beta_first_seed_eq_h (align : mat A.transpose b=diag (reflectedClock A) b) :
    betaSeed A (mat A.transpose b) 1 0=quadraticSeed A b := by
  let β := mat A.transpose b
  have r0 : reflectedStageWeight A β 0=β := by ext i; simp [reflectedStageWeight]
  have r1 : reflectedStageWeight A β 1=diag (reflectedClock A) β := by
    ext i
    simp [reflectedStageWeight,mul_comm]
  change ((1+0+1:ℕ):K) • mat A.transpose (reflectedStageWeight A β 0) -
    reflectedStageWeight A β 1=_
  rw [r0,r1,quadratic_seed_literal,←align]
  simp only [Nat.reduceAdd,Nat.cast_ofNat,β]

variable [CharZero K]

/-- This is the actual exceptional prefix, not an arbitrary
shift-one output. Its weighted first seed is the restricted
sharp h, with all of the same active numerical labels. -/
structure SharpExceptionalBetaPrefix
    (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Prop where
  paid : HasBetaOrder 1 11 (betaPrefixMatrix A) (betaPrefixWeight A b)
  seed : betaSeed (betaPrefixMatrix A) (betaPrefixWeight A b) 1 0 =
    quadraticSeed A b ∘ Fin.castLE betaPrefixLength
  rawTail : ∀ i : Fin 18,(16:ℕ)≤(i:ℕ) → quadraticSeed A b i=0
  labels : weightedSites (reflectedClock (betaPrefixMatrix A))
    (betaSeed (betaPrefixMatrix A) (betaPrefixWeight A b) 1 0) =
      weightedSites (reflectedClock A) (quadraticSeed A b)
  count : 5≤(weightedSites (reflectedClock (betaPrefixMatrix A))
    (betaSeed (betaPrefixMatrix A) (betaPrefixWeight A b) 1 0)).card
  nonzero : betaSeed (betaPrefixMatrix A) (betaPrefixWeight A b) 1 0≠0

theorem actual_sharp_exceptional_beta_prefix
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (silent : mat A.transpose b penultimate18=0) : SharpExceptionalBetaPrefix A b := by
  let β := mat A.transpose b
  have tail (i : Fin 18) (hi : (16:ℕ)≤(i:ℕ)) : β i=0 := by
    by_cases last : i=Fin.last 17
    · rw [last]
      exact mat_transpose_last ha b
    · have notLast : i.val≠17 := fun e=>last (Fin.ext e)
      have e : i=penultimate18 := by
        apply Fin.ext
        change (i:ℕ)=16
        have := i.isLt
        omega
      rw [e]
      exact silent
  obtain ⟨_,_,first,_,_,_,_⟩ := exists_actual_great_six_terminal ha ho f6
  have full := actual_beta_first_seed_eq_h (mat_transpose_b_eq_reflected first)
  have restrict : betaSeed (betaPrefixMatrix A) (betaPrefixWeight A b) 1 0 =
      quadraticSeed A b ∘ Fin.castLE betaPrefixLength := by
    rw [betaPrefixMatrix,betaPrefixWeight,beta_seed_prefix_of_suffix_zero ha betaPrefixLength tail,full]
  have ht (i : Fin 18) (hi : (16:ℕ)≤(i:ℕ)) : quadraticSeed A b i=0 := by
    rw [←full]
    exact beta_seed_zero_on_cut_suffix ha tail 1 0 i hi
  have eq : weightedSites (reflectedClock (betaPrefixMatrix A))
      (betaSeed (betaPrefixMatrix A) (betaPrefixWeight A b) 1 0)=
        weightedSites (reflectedClock A) (quadraticSeed A b) := by
    rw [restrict]
    exact beta_weightedSites_prefix_eq ha betaPrefixLength (quadraticSeed A b) ht
  have count : 5≤(weightedSites (reflectedClock (betaPrefixMatrix A))
      (betaSeed (betaPrefixMatrix A) (betaPrefixWeight A b) 1 0)).card := by
    rw [eq]
    exact (actual_sharp_reverse_h_band ha ho f6).2.2
  refine ⟨actual_beta_prefix_of_penultimate_zero ha ho silent,restrict,ht,eq,count,?_⟩
  intro z
  rw [z] at count
  simp [weightedSites] at count

#print axioms beta_seed_prefix_of_suffix_zero
#print axioms beta_weightedSites_prefix_eq
#print axioms actual_sharp_exceptional_beta_prefix

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
