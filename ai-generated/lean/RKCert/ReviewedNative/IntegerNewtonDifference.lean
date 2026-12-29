module
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonDifference
open scoped BigOperators fwdDiff Classical
open Finset

/-- The scalar finite difference is factorial times a Stirling number,
including in arbitrary commutative rings. -/
theorem power_difference {R : Type*} [CommRing R] (k j : ℕ) :
    Δ_[(1:ℕ)]^[j] (fun n : ℕ => (n:R)^k) 0 =
      ((Nat.stirlingSecond k j * j.factorial : ℕ):R) := by
  classical
  have he : (fun n : ℕ => (n:R)^k) =
      ∑ i ∈ range (k+1), ((Nat.stirlingSecond k i * i.factorial : ℕ):R) •
        (fun n : ℕ => (n.choose i:R)) := by
    funext n
    have h := congrArg (fun x : ℕ => (x:R)) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k)
    simpa [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc] using h
  rw [he,fwdDiff_iter_finsetSum]
  simp only [fwdDiff_iter_const_smul,Finset.sum_apply,Pi.smul_apply,fwdDiff_iter_choose_zero,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases hj : j∈range (k+1)
  · rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun h => False.elim (h hj)
  · rw [sum_eq_zero (fun i hi => by
      have hne : j≠i := fun h=>hj (h ▸ hi)
      simp [hne])]
    have hlt : k<j := by
      have hn : ¬j<k+1 := fun h=>hj (mem_range.mpr h)
      omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

section Monomials
variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- Product of scalar differences; the signed multivariate finite
difference of a monomial factors into these one-variable differences. -/
def monomialDifference (a b : ι → ℕ) : R :=
  ∏ i, Δ_[(1:ℕ)]^[a i] (fun n : ℕ => (n:R)^(b i)) 0

theorem monomialDifference_eq (a b : ι → ℕ) :
    monomialDifference (R:=R) a b =
      ∏ i, ((Nat.stirlingSecond (b i) (a i) * (a i).factorial : ℕ):R) := by
  unfold monomialDifference
  simp only [power_difference]

theorem monomialDifference_zero (a b : ι → ℕ) (h : ∃ i,b i<a i) :
    monomialDifference (R:=R) a b=0 := by
  rw [monomialDifference_eq]
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (mem_univ i) (by simp [Nat.stirlingSecond_eq_zero_of_lt hi])

theorem monomialDifference_self (a : ι → ℕ) :
    monomialDifference (R:=R) a a = ∏ i, ((a i).factorial:R) := by
  rw [monomialDifference_eq]
  simp [Nat.stirlingSecond_self]

/-- The literal alternating binomial sum, over the Cartesian lower box,
equals the product of scalar differences. -/
theorem monomialDifference_signed (a b : ι → ℕ) :
    monomialDifference (R:=R) a b =
      ∑ x : (i : ι) → Fin (a i+1),
        ∏ i, ((-1:R)^(a i-(x i).val) * ((a i).choose (x i).val:R)) *
          ((x i).val:R)^(b i) := by
  classical
  rw [←Fintype.prod_sum (fun i (x : Fin (a i+1)) =>
    ((-1:R)^(a i-x.val) * ((a i).choose x.val:R)) * (x.val:R)^(b i))]
  unfold monomialDifference
  apply Finset.prod_congr rfl
  intro i _
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [zero_add,nsmul_eq_mul,mul_one,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_natCast]
  symm
  exact Fin.sum_univ_eq_sum_range
    (fun x => (-1:R)^(a i-x) * ((a i).choose x:R) * (x:R)^(b i)) (a i+1)

def weightedOrder (w a : ι → ℕ) : ℕ := ∑ i,w i*a i

theorem monomialDifference_weight_zero (w a b : ι → ℕ)
    (h : weightedOrder w b < weightedOrder w a) :
    monomialDifference (R:=R) a b=0 := by
  apply monomialDifference_zero
  by_contra! hn
  have hh : weightedOrder w a≤weightedOrder w b :=
    Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_left _ (hn i))
  omega

theorem monomialDifference_equal_weight (w a b : ι → ℕ)
    (hw : ∀ i,0<w i) (h : weightedOrder w a=weightedOrder w b) (hne : a≠b) :
    monomialDifference (R:=R) a b=0 := by
  apply monomialDifference_zero
  by_contra! hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hlt : weightedOrder w a<weightedOrder w b :=
    Finset.sum_lt_sum (fun i _=>Nat.mul_le_mul_left _ (hn i)) ⟨i,mem_univ i,
      Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (hn i) hi) (hw i)⟩
  omega

theorem monomialDifference_factorial_dvd (a b : ι→ℕ) :
    (∏ i,((a i).factorial:ℤ)) ∣ monomialDifference (R:=ℤ) a b := by
  refine ⟨∏ i, (Nat.stirlingSecond (b i) (a i):ℤ),?_⟩
  rw [monomialDifference_eq,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

/-- Finite difference of a weighted polynomial at a prescribed multi-index. -/
def polynomialDifference (a : ι→ℕ) (S : Finset (ι→ℕ)) (c : (ι→ℕ)→R) : R :=
  ∑ b∈S,c b * monomialDifference a b

theorem polynomialDifference_above (w a : ι→ℕ) (S : Finset (ι→ℕ)) (c : (ι→ℕ)→R)
    (h : ∀ b∈S,weightedOrder w b<weightedOrder w a) :
    polynomialDifference a S c=0 := by
  unfold polynomialDifference
  apply Finset.sum_eq_zero
  intro b hb
  rw [monomialDifference_weight_zero w a b (h b hb),mul_zero]

/-- At the top weight, the difference extracts exactly the coefficient
of its monomial, multiplied by the product of the factorials. -/
theorem polynomialDifference_top (w a : ι→ℕ) (S : Finset (ι→ℕ)) (c : (ι→ℕ)→R)
    (hw : ∀ i,0<w i) (ha : a∈S) (h : ∀ b∈S,weightedOrder w b≤weightedOrder w a) :
    polynomialDifference a S c=c a * ∏ i,((a i).factorial:R) := by
  classical
  unfold polynomialDifference
  rw [sum_eq_single a,monomialDifference_self]
  · intro b hb hba
    rcases lt_or_eq_of_le (h b hb) with hlt|he
    · rw [monomialDifference_weight_zero w a b hlt,mul_zero]
    · rw [monomialDifference_equal_weight w a b hw he.symm hba.symm,mul_zero]
  · exact fun hn => False.elim (hn ha)

/-- Divisibility propagates from each polynomial coefficient to the
finite difference by the factorial and all required variable factors.
This is the algebraic induction step behind the tree symmetry lattice. -/
theorem polynomialDifference_divisible (a : ι→ℕ) (S : Finset (ι→ℕ))
    (r : ι→ℤ) (c : (ι→ℕ)→ℤ)
    (hc : ∀ b∈S,(∏ i,r i^b i) ∣ c b) :
    (∏ i, r i^a i * ((a i).factorial:ℤ)) ∣ polynomialDifference a S c := by
  classical
  unfold polynomialDifference
  rw [Finset.prod_mul_distrib]
  apply Finset.dvd_sum
  intro b hb
  by_cases hab : ∀ i,a i≤b i
  · have hd : (∏ i,r i^a i) ∣ ∏ i,r i^b i :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun i _=>pow_dvd_pow _ (hab i))
    exact mul_dvd_mul (hd.trans (hc b hb)) (monomialDifference_factorial_dvd a b)
  · push_neg at hab
    rw [monomialDifference_zero a b hab,mul_zero]
    exact dvd_zero _

end Monomials
end RKResearch.Certified.IntegerNewtonDifference
