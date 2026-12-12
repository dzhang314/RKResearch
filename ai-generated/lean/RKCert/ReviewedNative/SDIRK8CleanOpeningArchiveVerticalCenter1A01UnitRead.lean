module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01GradedModel
import Mathlib.Tactic.Ring

@[expose] public section

/-! Interpret the existing six-coordinate scaled integers using
one named inverse of 1470. Normalizing only exact zero permits
small fixed-window checks without any formal-series inverse. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open VerticalCenter1Model (centerOneCubic)

variable {R : Type*} [CommRing R]

def a01UnitRead (a u w : R) (p : A01Scaled) : R :=
  w^p.exponent*a01SixRead ((1470:R)*a) u p.numerator

def a01ZeroNormalized (p : A01Scaled) : A01Scaled :=
  if p.numerator=a01SixCast 0 then a01ScaledCast 0 else p

theorem a01_unit_read_of_fits (a u w : R) (inverse : w*(1470:R)=1)
    {p : A01Scaled} {y : R} (fit : A01Fits a u p y) :
    a01UnitRead a u w p=y := by
  rw [a01UnitRead,show a01SixRead ((1470:R)*a) u p.numerator=(1470:R)^p.exponent*y from fit,
    ←mul_assoc,←mul_pow,inverse,one_pow,one_mul]

theorem a01_fits_unit_read (a u w : R) (inverse : w*(1470:R)=1) (p : A01Scaled) :
    A01Fits a u p (a01UnitRead a u w p) := by
  have e : (1470:R)*w=1 := by rw [mul_comm,inverse]
  change a01SixRead ((1470:R)*a) u p.numerator=
    (1470:R)^p.exponent*(w^p.exponent*a01SixRead ((1470:R)*a) u p.numerator)
  rw [←mul_assoc,←mul_pow,e,one_pow,one_mul]

theorem a01_unit_read_cast (a u w : R) (k : ℤ) :
    a01UnitRead a u w (a01ScaledCast k)=(k:R) := by
  simp only [a01UnitRead,a01ScaledCast,a01_six_read_cast,pow_zero,one_mul]

theorem a01_unit_read_normalized (a u w : R) (p : A01Scaled) :
    a01UnitRead a u w (a01ZeroNormalized p)=a01UnitRead a u w p := by
  unfold a01ZeroNormalized
  split
  · rename_i z
    rw [a01_unit_read_cast]
    simp only [a01UnitRead,z,a01_six_read_cast,Int.cast_zero,mul_zero]
  · rfl

theorem a01_unit_read_add (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (p q : A01Scaled) :
    a01UnitRead a u w (a01ScaledAdd p q)=a01UnitRead a u w p+a01UnitRead a u w q :=
  a01_unit_read_of_fits a u w inverse
    (a01_scaled_add_fits a u clean cubic (a01_fits_unit_read a u w inverse p)
      (a01_fits_unit_read a u w inverse q))

theorem a01_unit_read_sub (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (p q : A01Scaled) :
    a01UnitRead a u w (a01ScaledSub p q)=a01UnitRead a u w p-a01UnitRead a u w q :=
  a01_unit_read_of_fits a u w inverse
    (a01_scaled_sub_fits a u clean cubic (a01_fits_unit_read a u w inverse p)
      (a01_fits_unit_read a u w inverse q))

theorem a01_unit_read_mul (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (p q : A01Scaled) :
    a01UnitRead a u w (a01ScaledMul p q)=a01UnitRead a u w p*a01UnitRead a u w q :=
  a01_unit_read_of_fits a u w inverse
    (a01_scaled_mul_fits a u clean cubic (a01_fits_unit_read a u w inverse p)
      (a01_fits_unit_read a u w inverse q))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
