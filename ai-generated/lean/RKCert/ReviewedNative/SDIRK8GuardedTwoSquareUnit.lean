module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareRow0
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareRow1
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareRow2
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareRow3
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareRow4
public import RKCert.ReviewedNative.SDIRK8GuardedSquareRead
import Mathlib.Tactic.FinCases
@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two
local notation "val" => IntegerPolyRootReplay.eval

theorem has_right_inverse {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0) :
    (matrixValue.map (fun p=>val p z))*(inverseValue.map (fun p=>val p z))=1:=by
  ext i j
  fin_cases i
  · exact dotRow0 z char root j
  · exact dotRow1 z char root j
  · exact dotRow2 z char root j
  · exact dotRow3 z char root j
  · exact dotRow4 z char root j

theorem matrix_is_unit {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0) :
    let u:=fun k=>val (input k) z
    IsUnit (FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)).det:=by
  let u:=fun k=>val (input k) z
  have h : FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)=matrixValue.map (fun p=>val p z):=by
    ext i j
    rw [GuardedSquare.value]
    fin_cases i
    · exact entryRow0 z char root j
    · exact entryRow1 z char root j
    · exact entryRow2 z char root j
    · exact entryRow3 z char root j
    · exact entryRow4 z char root j
  change IsUnit (FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)).det
  rw [h]
  exact det_unit _ _ (has_right_inverse z char root)

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
