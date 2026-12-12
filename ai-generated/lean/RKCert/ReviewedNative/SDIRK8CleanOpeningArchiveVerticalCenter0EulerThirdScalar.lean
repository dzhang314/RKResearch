module

public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Two scalar identities for the next Euler step. Neither
requires dividing by the center a or by a factorial. They do
not compute any RK coefficient or third jet. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TwoJet
open Polynomial

variable {R : Type*} [CommRing R]

private theorem coeff_X_derivative (p : R[X]) (n : ℕ) :
    ((X:R[X])*p.derivative).coeff n=(n:R)*p.coeff n := by
  cases n with
  | zero => simp only [coeff_X_mul_zero,Nat.cast_zero,zero_mul]
  | succ n =>
    rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

/-- Taylor-coefficient recurrence of one cleared Euler shift. It
is valid also at a=0 and in positive characteristic. -/
theorem taylor_euler_shift (a w : R) (A B : R[X]) (n : ℕ)
    (law : (X:R[X])*A.derivative=C w*A-B) :
    a*((n:R)+1)*(taylor a A).coeff (n+1)=
      (w-(n:R))*(taylor a A).coeff n-(taylor a B).coeff n := by
  have e:=congrArg (fun p : R[X]=>(taylor a p).coeff n) law
  simp only [taylor_mul,taylor_X,taylor_derivative,map_sub,taylor_C,add_mul,
    coeff_add,coeff_sub,coeff_C_mul,coeff_X_derivative,coeff_derivative] at e
  linear_combination e

/-- The third coefficient under the reciprocal trajectory uses
one coefficient triple, two successive Euler relations, and
one last lower shift. The factor six is entirely cleared. -/
theorem euler_third_coefficient_cleared
    (a w A₀ A₁ A₂ A₃ B₀ B₁ B₂ C₀ C₁ D₀ : R)
    (A0 : a*A₁=w*A₀-B₀)
    (A1 : 2*a*A₂=(w-1)*A₁-B₁)
    (A2 : 3*a*A₃=(w-2)*A₂-B₂)
    (B0 : a*B₁=(w-1)*B₀-C₀)
    (B1 : 2*a*B₂=(w-2)*B₁-C₁)
    (C0 : a*C₁=(w-2)*C₀-D₀) :
    6*(a^4*A₁+2*a^5*A₂+a^6*A₃+a^3*B₀+2*a^4*B₁+a^5*B₂+a^3*C₀)
      +3*a^4*C₁+a^3*D₀=w*(w+1)*(w+2)*a^3*A₀ := by
  linear_combination 2*a^5*A2+2*a^4*B1+a^3*C0+
    (w+4)*a^4*A1+(w+4)*a^3*B0+a^3*(w+1)*(w+2)*A0

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TwoJet
