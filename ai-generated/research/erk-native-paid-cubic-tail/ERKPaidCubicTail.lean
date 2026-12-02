module

public import RKCert.ReviewedNative.ERKWeightedNativeMoments

@[expose] public section

/-! # A literal tail with three or fewer positions has vanishing paid cubic tap -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree ERK11PaidPrefix WeightedNative
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}
variable {A : Matrix (Fin n) (Fin n) K} {b u : Fin n→K}

/-- One strict stage advance enlarges a literal zero prefix by one. -/
theorem strict_mat_adds_one_zero_prefix
    (st : ∀ i j,i≤j → A i j=0) (s : ℕ) (p : ∀ i : Fin n,i.val<s → u i=0)
    (i : Fin n) (hi : i.val<s+1) : mat A u i=0 := by
  change (∑ j : Fin n,A i j*u j)=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases ij : i≤j
  · rw [st _ _ ij,zero_mul]
  · have ji := lt_of_not_ge ij
    change j.val < i.val at ji
    rw [p _ (by omega),mul_zero]

variable [CharZero K]

/-- Cubic ordinary advance and the cubed reflected clock are the
same paid pairing (including the cubic factorial) on grade seven. -/
theorem order_eleven_cubic_tail_payment (h : HasOrder 11 A b)
    (hu : u∈treeSpace A 7) : (6:K)*tap A b 3 u=row (reflectedStageWeight A b 3) u := by
  let L : (Fin n→K) →ₗ[K] K := (6:K) • tap A b 3-row (reflectedStageWeight A b 3)
  have H : treeSpace A 7≤L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    have h0 : HasBetaOrder 0 11 A b := by
      have g := betaOrder_of_tap (m:=0) (r:=11) h (by decide)
      simpa only [pow_zero,one_apply_eq_self] using g
    have beta := betaProbe_reflect h0 t 0 3 (by omega)
    simp only [reflectedProbe,pow_zero,mul_one,Nat.zero_add] at beta
    change row (reflectedStageWeight A b 3) (normTree A t)=
      betaRise K 0 3*betaValue K 3 ((t.order : ℕ)+0) at beta
    have tt := tap_normTree h 3 t (by omega)
    change tap A b 3 (normTree A t)=betaValue K 3 t.order at tt
    have rise : betaRise K 0 3=6 := by norm_num [betaRise]
    rw [rise,Nat.add_zero,←tt] at beta
    rw [normTree,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at beta
    have nz : (t.forestFactorial : K)≠0 := Nat.cast_ne_zero.mpr t.forestFactorial.ne_zero
    apply LinearMap.mem_ker.mpr
    change 6*tap A b 3 (Φ t A)-row (reflectedStageWeight A b 3) (Φ t A)=0
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination -beta
  have z := LinearMap.mem_ker.mp (H hu)
  exact sub_eq_zero.mp z

/-- For an actual grade-seven vector supported only on the last three
rows, strictness kills its whole cubic advance. Thus its reflected
cubic moment must also vanish. -/
theorem order_eleven_paid_cubic_last_three_zero (h : HasOrder 11 A b)
    (st : ∀ i j,i≤j → A i j=0) (hu : u∈treeSpace A 7)
    (start : ℕ) (endOfTail : n≤start+3) (before : ∀ i : Fin n,i.val<start → u i=0) :
    row (reflectedStageWeight A b 3) u=0 := by
  have h1 : ∀ i : Fin n,i.val<start+1 → mat A u i=0 :=
    strict_mat_adds_one_zero_prefix st start before
  have h2 : ∀ i : Fin n,i.val<start+1+1 → mat A (mat A u) i=0 :=
    strict_mat_adds_one_zero_prefix st (start+1) h1
  have h3 : mat A (mat A (mat A u))=0 := by
    funext i
    apply strict_mat_adds_one_zero_prefix st (start+1+1) h2
    exact i.isLt.trans_le endOfTail
  have tapZero : tap A b 3 u=0 := by
    change tap A b (2+1) u=0
    rw [tap_succ,show 2=1+1 from rfl,tap_succ,show 1=0+1 from rfl,tap_succ,h3,map_zero]
  rw [←order_eleven_cubic_tail_payment h hu,tapZero,mul_zero]

#print axioms strict_mat_adds_one_zero_prefix
#print axioms order_eleven_cubic_tail_payment
#print axioms order_eleven_paid_cubic_last_three_zero

end
end RKResearch.Certified.Graded.Reverse
