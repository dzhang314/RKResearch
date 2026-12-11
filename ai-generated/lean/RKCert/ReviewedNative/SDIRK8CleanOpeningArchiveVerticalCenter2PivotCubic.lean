module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CubicLift
public import RKCert.ReviewedNative.MonicCoefficientModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal clock cubic for the future first-derivative pilot.
It is not the unrelated cubic factor of the degree-27 complement.
No cofactor or derivative is evaluated in this module. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial NormalizedTable VerticalCenter2Model
open _root_.RKResearch.Certified.MonicCoefficientModel

def literalTail : Fin 3→PointField := ![-551,-229,-35]
abbrev ResidueModel := Model literalTail

noncomputable def pivotCubic : PointField[X] := modulus literalTail

theorem pivot_cubic_literal :
    pivotCubic=C (502:PointField)*centerTwoPoly (559:PointField) := by
  have c0 : (502*(111*559-268):PointField)=551 := by decide
  have c1 : (502*(4*(357-147*559)):PointField)=229 := by decide
  have c2 : (502*(20*(36*559-96)):PointField)=35 := by decide
  have c3 : (502*840:PointField)=1 := by decide
  calc
    pivotCubic=(X:PointField[X])^3+C 35*X^2+C 229*X+C 551 := by
      simp [pivotCubic,modulus,coefficientPoly,literalTail,Fin.sum_univ_three]
      ring
    _=C (502:PointField)*centerTwoPoly (559:PointField) := by
      symm
      calc
        _=C (502*840:PointField)*X^3+C (502*(20*(36*559-96)):PointField)*X^2+
            C (502*(4*(357-147*559)):PointField)*X+C (502*(111*559-268):PointField) := by
          simp only [centerTwoPoly,map_mul]
          ring
        _=_:=by rw [c0,c1,c2,c3,C_1,one_mul]

theorem actual_pivot_cubic_eval {R : Type*} [CommRing R] (f : PointField→+*R) (a : R) :
    pivotCubic.eval₂ f a=(502:R)*centerTwoCubic (559:R) a := by
  rw [pivot_cubic_literal,center_two_poly_literal]
  let e:=eval₂RingHom f a
  change e (C (502:PointField)*centerTwoCubic (C (559:PointField)) (X:PointField[X]))=_
  have h502 : e (C (502:PointField))=(502:R) := by
    change (C (502:PointField)).eval₂ f a=_
    rw [eval₂_C,map_ofNat]
  have h559 : e (C (559:PointField))=(559:R) := by
    change (C (559:PointField)).eval₂ f a=_
    rw [eval₂_C,map_ofNat]
  have hx : e (X:PointField[X])=a := eval₂_X _ _
  rw [map_mul,h502,center_two_cubic_map e,h559,hx]

theorem actual_pivot_model_root {R : Type*} [CommRing R] (f : PointField→+*R) (a : R)
    (root : centerTwoCubic (559:R) a=0) :
    (modulus literalTail).eval₂ f a=0 := by
  change pivotCubic.eval₂ f a=0
  rw [actual_pivot_cubic_eval f a,root,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
