module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningPolynomials
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open Polynomial IntegerPolyRootReplay

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem coeff_integer_horner {R : Type*} [CommRing R] (t : ZP) (k : ℕ) :
    (IntegerPolyRootReplay.eval t (X:R[X])).coeff k=(t.getD k 0:R) := by
  induction t generalizing k with
  | nil => rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil,Int.cast_zero]
  | cons a t ih =>
    have ca : (a:R[X])=C (a:R) := (map_intCast (C : R→+*R[X]) a).symm
    cases k with
    | zero =>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,
        add_zero,List.getD_cons_zero]
    | succ k =>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,
        List.getD_cons_succ]
      exact ih k

theorem section_leading : (clockPoly (3:ZMod 1009)).coeff 36=174 := by
  rw [Section3.original_clock_poly,coeff_integer_horner]
  decide

theorem section_bezout : ∃a b : (ZMod 1009)[X],
    clockPoly (3:ZMod 1009)*a+normPoly (3:ZMod 1009)*b=1 := by
  let x : (ZMod 1009)[X]:=X
  refine ⟨IntegerPolyRootReplay.eval Section3.bezABlocks.flatten x,
    IntegerPolyRootReplay.eval Section3.bezBBlocks.flatten x,?_⟩
  have e:=Section3.bezout_value x
  have p0 : (1009:(ZMod 1009)[X])=0 := by
    calc
      _ = C (1009:ZMod 1009) := by rw [map_ofNat]
      _ = 0 := by rw [show (1009:ZMod 1009)=0 by decide,map_zero]
  rw [p0,zero_mul,zero_add,show Section3.clockSBlocks.flatten=Section3.clockS from rfl] at e
  rw [Section3.original_clock_poly,normPoly,map_ofNat,Section3.original_norm_value]
  simpa only [x,mul_comm] using e

/-- Only the integer certificate is reduced modulo 1009. No reduction of
coefficients of a characteristic-zero tableau is assumed. -/
theorem equalOpeningProjection_ne_zero : equalOpeningProjection≠0 := by
  let φ:=NativePencilProjection.zEval (3:ZMod 1009)
  have hx : φ (X:ℤ[X])=3 := Polynomial.eval₂_X _ _
  have f := clock_map φ (X:ℤ[X])
  have h := normPoly_map φ (X:ℤ[X])
  rw [hx] at f h
  have lc : (clockPoly (3:ZMod 1009)).coeff 36≠0 :=
    section_leading.trans_ne (by decide : (174:ZMod 1009)≠0)
  have nz : clockPoly (3:ZMod 1009)≠0 := fun e=>lc (by rw [e,coeff_zero])
  have full := le_antisymm (clock_degree (3:ZMod 1009)) (le_natDegree_of_ne_zero lc)
  have cap : (normPoly (3:ZMod 1009)).natDegree≤(normPoly (X:ℤ[X])).natDegree := by
    rw [←h];exact natDegree_map_le
  obtain ⟨a,b,bez⟩:=section_bezout
  have nonzero:=PaddedProjection.section_unit nz full cap (one_ne_zero : (1:ZMod 1009)≠0) a b
    (by simpa only [map_one] using bez)
  rw [←f,←h,Polynomial.resultant_map_map] at nonzero
  exact fun e=>nonzero ((congrArg φ e).trans (map_zero φ))

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
