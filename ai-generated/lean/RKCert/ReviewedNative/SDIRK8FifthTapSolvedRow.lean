module

public import RKCert.ReviewedNative.SDIRK8FifthTapCramerMoments
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Four normalized taps, in their original chronological order.
Only the nonzero opening increment and the genuine fourth-site head
are divided out; no separation of the fourth clock is required. -/
namespace RKResearch.Certified.Graded.DelayedRatio.FifthTaps
variable {K : Type*} [Field K] [CharZero K]

def solvedRow (t h y U V H Z : K) : Fin 4→K :=
  let m₃:=Z/H
  let m₂:=(V-t*U-h*(h-t)*m₃)/(2*t^2)
  let m₁:=(U-2*t*m₂-h*m₃)/t
  ![y-m₁-m₂-m₃,m₁,m₂,m₃]

/-- Reading the seed, its first two abscissa powers, and the head with a
unique eligible predecessor determines all four original coefficients. -/
theorem four_taps {t h y U V H Z m₀ m₁ m₂ m₃ : K} (nt : t≠0) (nH : H≠0)
    (seed : m₀+m₁+m₂+m₃=y) (clock : t*m₁+2*t*m₂+h*m₃=U)
    (square : t^2*m₁+4*t^2*m₂+h^2*m₃=V) (head : m₃*H=Z) :
    ![m₀,m₁,m₂,m₃]=solvedRow t h y U V H Z:=by
  have a : Z/H=m₃:=(div_eq_iff nH).2 head.symm
  have b : (V-t*U-h*(h-t)*m₃)/(2*t^2)=m₂:=by
    apply (div_eq_iff (mul_ne_zero (two_ne_zero' K) (pow_ne_zero 2 nt))).2
    linear_combination t*clock-square
  have c : (U-2*t*m₂-h*m₃)/t=m₁:=by
    apply (div_eq_iff nt).2
    linear_combination -clock
  have d : y-m₁-m₂-m₃=m₀:=by linear_combination -seed
  simp only [solvedRow,a,b,c,d]

end RKResearch.Certified.Graded.DelayedRatio.FifthTaps
