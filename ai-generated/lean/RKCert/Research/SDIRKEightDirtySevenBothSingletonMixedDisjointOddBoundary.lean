module

public import Mathlib.Tactic.Ring.Basic

/-! Scalar centered and reflected Legendre anchor gates. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointOddBoundary

theorem reflected_anchors_zero_intercept {K : Type*} [Field K]
    (A B d L₃ L₄ : K) (ht : (2 : K) ≠ 0) (hL : L₄ ≠ 0)
    (hp : (A+B*d)*L₄=L₃) (hq : (A-B*d)*L₄= -L₃) :
    A=0 := by
  have hu : (2*A)*L₄=0 := by
    calc
      (2*A)*L₄=(A+B*d)*L₄+(A-B*d)*L₄ := by ring1
      _=0 := by rw [hp,hq,add_neg_cancel]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hL)).resolve_left ht

theorem squared_anchor_ratio_difference {R : Type*} [CommRing R]
    (X Y ell alpha beta : R) :
    (X-ell)*(Y^2-alpha*Y+beta)-(Y-ell)*(X^2-alpha*X+beta) =
      (Y-X)*(X*Y-ell*(X+Y)+alpha*ell-beta) := by
  ring1

end RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointOddBoundary
