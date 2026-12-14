module

public import AuditQuadraticFitPhysical
public import AuditFixedCubicJoin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! Restore the three fixed rows and send the five actual squared-clock
reads to the reflected nodal consumer. No new selector polynomial table,
reciprocal, or lookup of the quadratic's coefficients. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit

open IntegerPolyRootReplay
open IntegerPolyRootReplay.Packing (read Expr)
open IntegerPolyRootReplay.RationalResidue (qEval)
open IntegerPolyRootReplay.ScaledResidueChain (Value)
open ConstructorInternal (vecAt eval_rat_singleton)
open IntegerGuard (D)
open CenteredF (headCenter)
open CubicCoeffGate (d)
open Polynomial (C X)
open scoped Polynomial

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

section
variable {K : Type*} [CommRing K]

private theorem head_fixed (y : K) (i : Fin 5) (j : Int)
    (h : sub (scale 2 (IntegerGuard.atClock i.val)) IntegerGuard.zd = scale d [j,-1]) :
    headCenter y i = (d : K)*read y (.atom [j,-1]) := by
  simpa only [headCenter, Packing.read, eval_sub, eval_scale, Int.cast_ofNat] using
    congrArg (fun p => eval p y) h

private theorem W0 (y : K) : headCenter y 0 = (d : K)*read y w0 :=
  head_fixed y 0 26 (by decide +kernel)
private theorem W1 (y : K) : headCenter y 1 = (d : K)*read y w1 :=
  head_fixed y 1 104 (by decide +kernel)
private theorem W2 (y : K) : headCenter y 2 = (d : K)*read y w2 :=
  head_fixed y 2 182 (by decide +kernel)

private theorem square {y : K} {i : Fin 5} {w : Expr}
    (h : headCenter y i = (d : K)*read y w) :
    (headCenter y i)^2 = read y (.coeff (d^2) (.times w w)) := by
  rw [h, mul_pow]
  change (d : K)^2 * (read y w)^2 = ((d^2 : Int) : K) * (read y w * read y w)
  rw [Int.cast_pow, pow_two (read y w)]

private theorem S0_eq (y : K) : (headCenter y 0)^2 = read y S0 := square (W0 y)
private theorem S1_eq (y : K) : (headCenter y 1)^2 = read y S1 := square (W1 y)
private theorem S2_eq (y : K) : (headCenter y 2)^2 = read y S2 := square (W2 y)

private theorem diff10 (y : K) : read y S1 - read y S0 = 156*(d : K)^2*read y b2 := by
  simp only [S1, S0, w1, w0, b2, Packing.read, eval, Int.cast_neg, Int.cast_one,
    Int.cast_pow, Int.cast_ofNat, mul_zero, add_zero]
  ring

end

section
variable {K : Type*} [Field K]

-- These are factors in the physical variable s, not in the selector y.
private noncomputable def linear (y : K) (a : Expr) : K[X] :=
  C ((D : K)^2)*X - C (read y a)

private noncomputable def term (y : K) (c a b : Expr) : K[X] :=
  C (read y c)*(linear y a*linear y b)

noncomputable def fitPolynomial (y : K) : K[X] :=
  C ((γ : K)*(D : K))*(term y c0 S1 S2 + term y c1 S0 S2 + term y c2 S0 S1)

theorem eval_fitPolynomial (y s : K) :
    (fitPolynomial y).eval s = (γ : K)*(D : K)*t y ((D : K)^2*s) := by
  simp only [fitPolynomial, term, linear, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, t]

theorem degree_fitPolynomial (y : K) : (fitPolynomial y).natDegree ≤ 2 := by
  have lin (a : Expr) : (linear y a).natDegree ≤ 1 := by
    unfold linear
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    · rw [Polynomial.natDegree_C]; decide
  have quad (c a b : Expr) : (term y c a b).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (lin a) (lin b)))
  unfold fitPolynomial
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le (quad c0 S1 S2) (quad c1 S0 S2))
      (quad c2 S0 S1))

variable [CharZero K] {y : K}

/-- At a fixed node only its own term remains. The middle node has
one negative difference, the first node two, the last none. -/
private theorem fixed_scalar (d g x y z l m n a b c : K) :
    g*(d*x)*(a*y*z*l*((-(156*d^2*n))*(-(312*d^2*m)))) =
      2*156^2*d^5*(x*y*z*l*m*n)*1*(g*a) ∧
    g*(d*y)*(256*b*x*z*m*(156*d^2*n*(-(156*d^2*l)))) =
      2*156^2*d^5*(x*y*z*l*m*n)*(-2)*(64*g*b) ∧
    g*(d*z)*(275*c*x*y*n*(312*d^2*m*(156*d^2*l))) =
      2*156^2*d^5*(x*y*z*l*m*n)*(11/5)*(125*g*c) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem fixed_values (y : K) :
    (γ : K)*headCenter y 0*t y ((headCenter y 0)^2) =
      J y*qEval (vecAt selectedDefect 0) y*u9.read y ∧
    (γ : K)*headCenter y 1*t y ((headCenter y 1)^2) =
      J y*qEval (vecAt selectedDefect 1) y*u8.read y ∧
    (γ : K)*headCenter y 2*t y ((headCenter y 2)^2) =
      J y*qEval (vecAt selectedDefect 2) y*u7.read y := by
  have g0 : qEval (vecAt selectedDefect 0) y = (1 : K) := RationalResidue.eval_one
  have g1 : qEval (vecAt selectedDefect 1) y = (-2 : K) := by
    change qEval [(-2 : ℚ)] y = _
    simpa only [Rat.cast_neg, Rat.cast_ofNat] using eval_rat_singleton (-2 : ℚ) y
  have g2 : qEval (vecAt selectedDefect 2) y = (11/5 : K) := by
    change qEval [(11/5 : ℚ)] y = _
    simpa only [Rat.cast_div, Rat.cast_ofNat] using eval_rat_singleton (11/5 : ℚ) y
  have d01 : read y S0 - read y S1 = -(156*(d : K)^2*read y b2) := by rw [← diff10, neg_sub]
  have d02 : read y S0 - read y S2 = -(312*(d : K)^2*read y b1) := by rw [← diff20, neg_sub]
  have d12 : read y S1 - read y S2 = -(156*(d : K)^2*read y b0) := by rw [← diff21, neg_sub]
  rw [S0_eq, S1_eq, S2_eq, W0, W1, W2, g0, g1, g2]
  simp only [t, sub_self, zero_mul, mul_zero, zero_add, add_zero, diff10, diff20, diff21,
    d01, d02, d12, c0, c1, c2, J, G, Packing.read, Value.read, eval_scale,
    scales.1, scales.2.1, Int.cast_mul, Int.cast_ofNat]
  exact fixed_scalar _ _ _ _ _ _ _ _ _ _ _

/-- Distinct centered squares pay the off-diagonal factors.  The middle
factor b1 equals w1; no extra nonvanishing certificate is needed. -/
theorem J_ne_zero (root : eval P y = 0) : J y ≠ 0 := by
  have h (i : Fin 5) : headCenter y i ≠ 0 := by
    rw [head_physical]
    exact mul_ne_zero D_ne_zero (ReflectedNodal.centered_ne_zero _ _
      (eval_selected_clock_injective root) (eval_selected_clock_reflected root) i)
  have sep (i j : Fin 5) (hij : i ≠ j) :
      (headCenter y i)^2 - (headCenter y j)^2 ≠ 0 := by
    rw [head_physical y i, head_physical y j, mul_pow, mul_pow]
    exact sub_ne_zero.mpr fun he => hij (eval_selected_double_defect_square_injective root
      (mul_left_cancel₀ (pow_ne_zero 2 (D_ne_zero (K := K))) he))
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h10 := sep 1 0 (by decide)
  have h21 := sep 2 1 (by decide)
  rw [W0] at h0
  rw [W1] at h1
  rw [W2] at h2
  rw [S1_eq, S0_eq, diff10] at h10
  rw [S2_eq, S1_eq, diff21] at h21
  have head := mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul h0)
    (right_ne_zero_of_mul h1)) (right_ne_zero_of_mul h2)
  have hg : read y G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero head (right_ne_zero_of_mul h21))
      (right_ne_zero_of_mul h1)) (right_ne_zero_of_mul h10)
  unfold J
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 (left_ne_zero_of_mul h0))) hg

theorem fit_all (root : eval P y = 0) (i : Fin 5) :
    J y * R y * selectedDoubleDefectNumerator y i =
      selectedDoubleDefectDenominator y i * (fitPolynomial y).eval (selectedDoubleDefectSquare y i) := by
  rw [eval_fitPolynomial]
  obtain ⟨u,v,w⟩ := fixed_values y
  fin_cases i
  · exact physical_fit (i := 0) (finish_opening _ _ _ _ _ _ _ _ _ _ u
      (eval_defectNumerator_opening root 0) (CubicCoeffGate.slot9 root))
  · exact physical_fit (i := 1) (finish_opening _ _ _ _ _ _ _ _ _ _ v
      (eval_defectNumerator_opening root 1) (CubicCoeffGate.slot8 root))
  · exact physical_fit (i := 2) (finish_opening _ _ _ _ _ _ _ _ _ _ w
      (eval_defectNumerator_opening root 2) (CubicCoeffGate.slot7 root))
  · exact physical_fitA root
  · exact physical_fitM root

/-- Both literal even double-defect moments, at every selector root. -/
theorem eval_selected_double_defects (root : eval P y = 0) :
    selectedEvenDoubleDefect y 0 = 0 ∧ selectedEvenDoubleDefect y 1 = 0 :=
  eval_selected_double_defects_of_cleared_quadratic_fit root (J y * R y)
    (mul_ne_zero (J_ne_zero root) (R_ne_zero root)) (fitPolynomial y) (degree_fitPolynomial y)
    (fit_all root)

#print axioms degree_fitPolynomial
#print axioms J_ne_zero
#print axioms fit_all
#print axioms eval_selected_double_defects
end
end RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit
