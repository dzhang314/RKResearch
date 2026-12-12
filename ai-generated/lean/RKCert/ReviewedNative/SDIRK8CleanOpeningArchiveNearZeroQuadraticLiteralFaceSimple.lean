module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockFaceLiteral
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticFaceUnit
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Small exact calculations on the four-coefficient cubic fixture.
The separate width-four check is still needed to identify this
fixture with the constant face of the stock clock tensor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

noncomputable def quadraticSimpleOrdinate (b : K) : K := (162+90*b)/13

private theorem simple_sq (b : K) (hb : b^2=3) :
    (quadraticSimpleOrdinate b)^2=(50544+29160*b)/169 := by
  unfold quadraticSimpleOrdinate
  linear_combination ((8100:K)/169)*hb

private theorem simple_cu (b : K) (hb : b^2=3) :
    (quadraticSimpleOrdinate b)^3=(16061328+9272880*b)/2197 := by
  calc
    _=quadraticSimpleOrdinate b*(quadraticSimpleOrdinate b)^2 := by ring
    _=_ := by
      rw [simple_sq b hb]
      unfold quadraticSimpleOrdinate
      linear_combination ((90:K)*29160/2197)*hb

private theorem limb_powers (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (a+b)^2=5+2*a*b ∧ (a+b)^3=11*a+9*b := by
  have h2 : (a+b)^2=5+2*a*b := by linear_combination ha+hb
  refine ⟨h2,?_⟩
  calc
    _=(a+b)*(a+b)^2 := by ring
    _=_ := by rw [h2]; linear_combination (2*b)*ha+(2*a)*hb

private noncomputable def bLin1 (a : K) : K :=
  (0x3ea12008d-9*0x6539d573)/2-2*0x1017de72*a

private noncomputable def bLin2 (a : K) : K :=
  (-0x26d96d05+9*0x3eac267)/2+2*0xa2bd36*a

private noncomputable def bLin3 (a : K) : K :=
  (0x804efd-9*0xbaa17)/2-2*0x41fbe*a

theorem literal_quadratic_clock_face_zero (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (quadraticClockFaceLiteral (a+b)).eval (quadraticSimpleOrdinate b)=0 := by
  obtain ⟨h2,h3⟩:=limb_powers a b ha hb
  unfold quadraticClockFaceLiteral
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow]
  rw [simple_sq b hb,simple_cu b hb,h2,h3]
  unfold quadraticSimpleOrdinate
  have aux := congrArg (fun x=>((bLin1 a)*(90/13)+
    (bLin2 a)*(29160/169)+(bLin3 a)*(9272880/2197))*x) hb
  simp only [bLin1,bLin2,bLin3] at aux
  linear_combination aux

private theorem derivative_cubic_eval (A B C₁ D y : K) :
    (C A+C B*X+C C₁*X^2+C D*X^3).derivative.eval y=
      B+2*C₁*y+3*D*y^2 := by
  simp [derivative_add,derivative_mul,derivative_pow] <;> ring

theorem literal_quadratic_clock_face_derivative_read (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (quadraticClockFaceLiteral (a+b)).derivative.eval (quadraticSimpleOrdinate b)=
      quadraticFaceDerivative (a+b) := by
  obtain ⟨h2,h3⟩:=limb_powers a b ha hb
  unfold quadraticClockFaceLiteral quadraticFaceDerivative
  rw [derivative_cubic_eval,simple_sq b hb,h2,h3]
  unfold quadraticSimpleOrdinate
  have aux := congrArg (fun x=>
    (2*(bLin2 a)*(90/13)+3*(bLin3 a)*(29160/169))*x) hb
  simp only [bLin2,bLin3] at aux
  linear_combination aux

theorem literal_quadratic_clock_face_simple (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (quadraticClockFaceLiteral (a+b)).derivative.eval (quadraticSimpleOrdinate b)≠0 := by
  rw [literal_quadratic_clock_face_derivative_read a b ha hb]
  exact literal_quadratic_face_derivative_ne_zero a b ha hb

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
