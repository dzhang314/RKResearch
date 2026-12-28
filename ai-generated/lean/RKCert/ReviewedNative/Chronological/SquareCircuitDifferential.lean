module

public import RKCert.ReviewedNative.Chronological.SquareCircuitSpectral
import Mathlib.Tactic.Ring

@[expose] public section

/-! The differential factor construction is algebraic. Every factor
preserves the degree bound on coefficient polynomials and increases
the differential order by two. -/

namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
variable {K : Type*} [Field K]

def principal : K[X] := 1-X^2

def differentialFactor (ell : K) (P : K[X]) : K[X] :=
  principal * (derivative^[2]) P - X * derivative P + C ell * P

def coefficient0 (ell : K) (P : K[X]) : K[X] := differentialFactor ell P
def coefficient1 (P : K[X]) : K[X] := 2 * principal * derivative P - X*P
def coefficient2 (P : K[X]) : K[X] := principal * P

/-- Leibniz expansion of one factor acting on one differential term. -/
theorem factor_term (ell : K) (P G : K[X]) (j : ℕ) :
    differentialFactor ell (P * (derivative^[j]) G) =
      coefficient0 ell P * (derivative^[j]) G +
      coefficient1 P * (derivative^[j+1]) G +
      coefficient2 P * (derivative^[j+2]) G := by
  simp only [differentialFactor, coefficient0, coefficient1, coefficient2,
    Function.iterate_succ_apply', Function.iterate_zero_apply, derivative_mul, derivative_add]
  ring

/-- The three coefficient updates pay exactly their increases in
differential order. -/
theorem principal_degree : (principal : K[X]).natDegree ≤ 2 := by
  unfold principal
  exact (natDegree_sub_le _ _).trans (by simp [natDegree_pow])

theorem coefficient0_degree (ell : K) (P : K[X]) :
    (coefficient0 ell P).natDegree≤P.natDegree := by
  by_cases h : P.natDegree<2
  · rcases Nat.lt_succ_iff.mp h with h'
    have hD : (derivative^[2]) P=0 := iterate_derivative_eq_zero h
    unfold coefficient0 differentialFactor
    rw [hD, mul_zero, zero_sub]
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_neg]
      by_cases hn : P.natDegree=0
      · rw [derivative_of_natDegree_zero hn, mul_zero, natDegree_zero, hn]
      · have hd := natDegree_derivative_le P
        have hb := natDegree_mul_le (p:=(X:K[X])) (q:=P.derivative)
        rw [natDegree_X] at hb
        omega
    · exact natDegree_C_mul_le _ _
  · have hP := natDegree_iterate_derivative P 2
    have hd := natDegree_derivative_le P
    have hb := natDegree_mul_le (p:=principal) (q:=(derivative^[2]) P)
    have hc := principal_degree (K:=K)
    have hx := natDegree_mul_le (p:=(X:K[X])) (q:=P.derivative)
    rw [natDegree_X] at hx
    unfold coefficient0 differentialFactor
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
    · exact natDegree_C_mul_le _ _

theorem coefficient1_degree (P : K[X]) :
    (coefficient1 P).natDegree≤P.natDegree+1 := by
  have h := natDegree_derivative_le P
  have hp := principal_degree (K:=K)
  have h0 := natDegree_mul_le (p:=(2:K[X])) (q:=principal)
  have h2 : (2:K[X]).natDegree=0 := by simp
  rw [h2, zero_add] at h0
  have h1 := natDegree_mul_le (p:=(2:K[X])*principal) (q:=P.derivative)
  have hx := natDegree_mul_le (p:=(X:K[X])) (q:=P)
  rw [natDegree_X] at hx
  by_cases hn : P.natDegree=0
  · unfold coefficient1
    rw [derivative_of_natDegree_zero hn, mul_zero, zero_sub, natDegree_neg]
    omega
  · exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))

theorem coefficient2_degree (P : K[X]) :
    (coefficient2 P).natDegree≤P.natDegree+2 := by
  have h := principal_degree (K:=K)
  have hm := natDegree_mul_le (p:=principal) (q:=P)
  unfold coefficient2
  omega

def factorMap (ell : K) : K[X] →ₗ[K] K[X] :=
  (LinearMap.mulLeft K principal).comp ((derivative : Module.End K K[X])^2) -
    (LinearMap.mulLeft K X).comp derivative + LinearMap.mulLeft K (C ell)

@[simp] theorem factorMap_apply (ell : K) (P : K[X]) :
    factorMap ell P = differentialFactor ell P := by
  simp only [factorMap, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Module.End.pow_apply, differentialFactor]

@[simp] theorem coefficient0_zero (ell : K) : coefficient0 ell (0:K[X])=0 := by
  simp [coefficient0, differentialFactor]

@[simp] theorem coefficient1_zero : coefficient1 (0:K[X])=0 := by
  simp [coefficient1]

@[simp] theorem coefficient2_zero : coefficient2 (0:K[X])=0 := by
  simp [coefficient2]

def liftCoeff (ell : K) (F : ℕ → K[X]) (j : ℕ) : K[X] :=
  coefficient0 ell (F j) +
    (if 0<j then coefficient1 (F (j-1)) else 0) +
    (if 1<j then coefficient2 (F (j-2)) else 0)

theorem liftCoeff_outside (ell : K) (F : ℕ → K[X]) (d j : ℕ)
    (zero : ∀ k>d, F k=0) (hj : d+2<j) : liftCoeff ell F j=0 := by
  simp [liftCoeff, zero j (by omega), zero (j-1) (by omega), zero (j-2) (by omega)]

theorem liftCoeff_degree (ell : K) (F : ℕ → K[X])
    (degree : ∀ j, (F j).natDegree≤j) (j : ℕ) :
    (liftCoeff ell F j).natDegree≤j := by
  unfold liftCoeff
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (coefficient0_degree ell (F j)).trans (degree j)
    · split
      · rename_i h
        have hb := (coefficient1_degree (F (j-1))).trans
          (Nat.add_le_add_right (degree (j-1)) 1)
        exact hb.trans (by omega)
      · simp
  · split
    · rename_i h
      have hb := (coefficient2_degree (F (j-2))).trans
        (Nat.add_le_add_right (degree (j-2)) 2)
      exact hb.trans (by omega)
    · simp

theorem liftCoeff_top (ell : K) (F : ℕ → K[X]) (d : ℕ)
    (zero : ∀ k>d, F k=0) :
    liftCoeff ell F (d+2)=principal*F d := by
  simp [liftCoeff, zero (d+2) (by omega), show d+2-1=d+1 by omega,
    zero (d+1) (by omega), coefficient2,
    show 0<d+2 by omega, show 1<d+2 by omega]

/-- The canonical differential polynomial expansion of one factor. -/
theorem differential_lift (ell : K) (F : ℕ → K[X]) (d : ℕ) (G : K[X])
    (zero : ∀ k>d, F k=0) :
    differentialApply (d+2) (liftCoeff ell F) G =
      differentialFactor ell (differentialApply d F G) := by
  unfold differentialApply
  rw [← factorMap_apply, map_sum]
  simp only [factorMap_apply, factor_term, liftCoeff, add_mul, Finset.sum_add_distrib]
  have h0 : (∑ j ∈ Finset.range (d+2+1),
      coefficient0 ell (F j) * (derivative^[j]) G) =
      ∑ j ∈ Finset.range (d+1), coefficient0 ell (F j) * (derivative^[j]) G := by
    rw [Finset.sum_range_succ, zero (d+2) (by omega), coefficient0_zero, zero_mul, add_zero,
      Finset.sum_range_succ, zero (d+1) (by omega), coefficient0_zero, zero_mul, add_zero]
  have h1 : (∑ j ∈ Finset.range (d+2+1),
      (if 0<j then coefficient1 (F (j-1)) else 0) * (derivative^[j]) G) =
      ∑ j ∈ Finset.range (d+1), coefficient1 (F j) * (derivative^[j+1]) G := by
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel, Nat.lt_irrefl,
      ite_false, zero_mul, add_zero]
    rw [Finset.sum_range_succ, zero (d+1) (by omega), coefficient1_zero, zero_mul, add_zero]
  have h2 : (∑ j ∈ Finset.range (d+2+1),
      (if 1<j then coefficient2 (F (j-2)) else 0) * (derivative^[j]) G) =
      ∑ j ∈ Finset.range (d+1), coefficient2 (F j) * (derivative^[j+2]) G := by
    rw [Finset.sum_range_succ']
    simp only [show ¬1<0 by omega, ite_false, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [show ¬1<0+1 by omega, ite_false, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [ite_eq_left (by omega : 1<j+1+1), show j+1+1-2=j by omega]
  rw [h0,h1,h2]

/-- Coefficients of a product of shifted differential factors.
Order is chronological; the most recently appended factor acts last. -/
def factorCoeffs : List K → ℕ → K[X]
  | [], j => if j=0 then 1 else 0
  | ell::ls, j => liftCoeff ell (factorCoeffs ls) j

def factorProduct : List K → K[X] → K[X]
  | [], G => G
  | ell::ls, G => differentialFactor ell (factorProduct ls G)

theorem factorCoeffs_outside (ls : List K) (j : ℕ) (hj : 2*ls.length<j) :
    factorCoeffs ls j=0 := by
  induction ls generalizing j with
  | nil => simp [factorCoeffs, show j≠0 by simp only [List.length_nil, mul_zero] at hj; omega]
  | cons ell ls ih =>
    apply liftCoeff_outside ell (factorCoeffs ls) (2*ls.length) j ih
    simp only [List.length_cons] at hj
    omega

theorem factorCoeffs_degree (ls : List K) (j : ℕ) :
    (factorCoeffs ls j).natDegree≤j := by
  induction ls generalizing j with
  | nil => simp [factorCoeffs]; split <;> simp
  | cons ell ls ih => exact liftCoeff_degree ell (factorCoeffs ls) ih j

theorem factorCoeffs_top (ls : List K) :
    factorCoeffs ls (2*ls.length)=principal^ls.length := by
  induction ls with
  | nil => simp [factorCoeffs]
  | cons ell ls ih =>
    rw [show 2*(ell::ls).length=2*ls.length+2 by simp; omega]
    change liftCoeff ell (factorCoeffs ls) (2*ls.length+2)=_
    rw [liftCoeff_top ell (factorCoeffs ls) (2*ls.length) (factorCoeffs_outside ls),
      ih, List.length_cons, pow_succ']

theorem factorCoeffs_spec (ls : List K) (G : K[X]) :
    differentialApply (2*ls.length) (factorCoeffs ls) G=factorProduct ls G := by
  induction ls with
  | nil => simp [differentialApply, factorCoeffs, factorProduct]
  | cons ell ls ih =>
    rw [show 2*(ell::ls).length=2*ls.length+2 by simp; omega]
    change differentialApply (2*ls.length+2) (liftCoeff ell (factorCoeffs ls)) G =
      differentialFactor ell (factorProduct ls G)
    rw [differential_lift ell (factorCoeffs ls) (2*ls.length) G (factorCoeffs_outside ls), ih]

end
end RKResearch.Certified.Graded.SquareCircuit
