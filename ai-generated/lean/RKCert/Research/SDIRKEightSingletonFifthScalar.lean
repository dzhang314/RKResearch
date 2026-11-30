module

public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.LinearCombination

/-! Scalar certificates for four-row rank and actual opposite-D fifth reductions. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightSingletonFifthScalar

theorem fourth_cubic_numerator {R : Type*} [CommRing R] (u w : R) :
    let k := 1+2*u-u^2
    let d := -2+u+4*u^2-u^3
    let f := (u-2)*(4*u^2+u-2)
    let q := u^5-6*u^4+8*u^3+8*u^2-3*u-2
    let a := -(u-2)*(u^2+u-1)
    let b := (u-2)*(u-1)^2
    let j := 3*(d-2*a)*w+3*(a-b)*w^2+b*w^3+b-3*a
    d*k*j-(k*f+q*w)*(d+2*a*w+b*w^2) =
      -2*u^3*(u-2)*(u-1)^2*w*(w-u)*(w-2*u) := by
  dsimp; ring1

/-- Clear the cubic interpolation coefficient without assuming it is a unit. -/
theorem opposite_fifth_row {R : Type*} [CommRing R] (z d a Rv e T J W r : R)
    (hr : r=a*d) (hp : z*(Rv-e)+z*a*(z-T)=J-W) :
    r*z^2+(d*(Rv-e)-r*T)*z-d*(J-W)=0 := by
  rw [hr]
  linear_combination d*hp

/-- Two paid literal fifth rows give a nominal quadratic resultant even at a degree loss. -/
theorem quadratic_resultant_zero {R : Type*} [CommRing R] (a b c j k l z : R)
    (hf : a*z^2+b*z+c=0) (hg : j*z^2+k*z+l=0) :
    (a*l-j*c)^2-(a*k-j*b)*(b*l-k*c)=0 := by
  have hd : a*l-j*c=-(a*k-j*b)*z := by linear_combination a*hg-j*hf
  have he : b*l-k*c=(a*k-j*b)*z^2 := by linear_combination b*hg-k*hf
  rw [hd,he]
  ring1

/-- A third paid endpoint quadratic provides the true affine coefficient minor. -/
theorem three_quadratics_determinant_zero {R : Type*} [CommRing R]
    (a b c d e f j k l z : R)
    (hf : a*z^2+b*z+c=0) (hg : d*z^2+e*z+f=0) (hh : j*z^2+k*z+l=0) :
    a*(e*l-f*k)-b*(d*l-f*j)+c*(d*k-e*j)=0 := by
  linear_combination (d*k-e*j)*hf+(b*j-a*k)*hg+(a*e-b*d)*hh

end RKCert.Research.SDIRKEightSingletonFifthScalar
