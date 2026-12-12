module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MomentPowerRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01UnitRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Weighted reads of the shared diagonal bank use direct
integer limbs, with one named denominator exponent. Multiplying
by A+B*u never invokes the cubic multiplier. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open RKResearch.Certified.CubicCubicQuadraticReplay (v2 v3)

variable {R : Type*} [CommRing R]

def i38AffineTimesOpening (c : ℤ×ℤ) (p : A01Opening) : A01Opening :=
  (c.1*p.1+c.2*p.2,c.1*p.2+c.2*p.1+2*c.2*p.2)

def i38AffineTimesSix (c : ℤ×ℤ) (p : A01Six) : A01Six :=
  (i38AffineTimesOpening c p.1,i38AffineTimesOpening c p.2.1,i38AffineTimesOpening c p.2.2)

private theorem i38_affine_times_opening_read (u : R) (clean : u^2=1+2*u)
    (c : ℤ×ℤ) (p : A01Opening) :
    a01OpeningRead u (i38AffineTimesOpening c p)=i38MomentAffineRead u c*a01OpeningRead u p := by
  simp only [a01OpeningRead,i38AffineTimesOpening,i38MomentAffineRead,v2,
    Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination (-(c.2:R)*(p.2:R))*clean

theorem i38_affine_times_six_read (x u : R) (clean : u^2=1+2*u)
    (c : ℤ×ℤ) (p : A01Six) :
    a01SixRead x u (i38AffineTimesSix c p)=i38MomentAffineRead u c*a01SixRead x u p := by
  simp only [a01SixRead,v3,i38AffineTimesSix,i38_affine_times_opening_read u clean]
  ring

structure I38AffineTerm where
  weight : ℤ×ℤ
  value : A01Scaled

def i38AffineTermNumerator (N : ℕ) (t : I38AffineTerm) : A01Six :=
  if t.weight=(0,0) then a01SixCast 0 else
    let m:=(1470:ℤ)^(N-t.value.exponent)
    i38AffineTimesSix (m*t.weight.1,m*t.weight.2) t.value.numerator

def i38AffineRowNumerator (N : ℕ) : List I38AffineTerm→A01Six
  | []=>a01SixCast 0
  | t::ts=>a01SixAdd (i38AffineTermNumerator N t) (i38AffineRowNumerator N ts)

def i38AffineRow (N : ℕ) (ts : List I38AffineTerm) : A01Scaled :=
  ⟨i38AffineRowNumerator N ts,N⟩

private theorem i38_grade_unit_cancel (w : R) (inverse : w*(1470:R)=1)
    (N e : ℕ) (bound : e≤N) :
    w^N*(1470:R)^(N-e)=w^e := by
  have h : w^N=w^(N-e)*w^e := by rw [←pow_add,Nat.sub_add_cancel bound]
  calc
    _=(w^(N-e)*(1470:R)^(N-e))*w^e := by rw [h]; ring
    _=_ := by rw [←mul_pow,inverse,one_pow,one_mul]

private theorem i38_affine_term_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (N : ℕ) (t : I38AffineTerm) (bound : t.value.exponent≤N) :
    w^N*a01SixRead ((1470:R)*a) u (i38AffineTermNumerator N t)=
      i38MomentAffineRead u t.weight*a01UnitRead a u w t.value := by
  by_cases z : t.weight=(0,0)
  · simp only [i38AffineTermNumerator,z,if_true,a01_six_read_cast,Int.cast_zero,mul_zero,
      i38MomentAffineRead,zero_mul,add_zero]
  · simp only [i38AffineTermNumerator,z,if_false,i38_affine_times_six_read _ u clean,
      i38MomentAffineRead,a01UnitRead,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    have h:=i38_grade_unit_cancel w inverse N t.value.exponent bound
    linear_combination ((t.weight.1:R)+(t.weight.2:R)*u)*
      a01SixRead ((1470:R)*a) u t.value.numerator*h

theorem i38_affine_row_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (N : ℕ) (ts : List I38AffineTerm)
    (bound : ∀t∈ts,t.value.exponent≤N) :
    a01UnitRead a u w (i38AffineRow N ts)=
      (ts.map (fun t=>i38MomentAffineRead u t.weight*a01UnitRead a u w t.value)).sum := by
  induction ts with
  | nil =>
    simp only [i38AffineRow,i38AffineRowNumerator,a01UnitRead,a01_six_read_cast,
      Int.cast_zero,mul_zero,List.map_nil,List.sum_nil]
  | cons t ts ih =>
    have h₁:=i38_affine_term_read a u w inverse clean N t (bound t (by simp))
    have h₂:=ih (fun r hr=>bound r (List.mem_cons_of_mem t hr))
    change w^N*a01SixRead ((1470:R)*a) u (i38AffineRowNumerator N ts)=_ at h₂
    change w^N*a01SixRead ((1470:R)*a) u (i38AffineRowNumerator N (t::ts))=_
    simp only [i38AffineRowNumerator,a01_six_read_add,mul_add,h₁,h₂,List.map_cons,List.sum_cons]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
