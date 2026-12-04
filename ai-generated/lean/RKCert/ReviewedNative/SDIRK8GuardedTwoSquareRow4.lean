module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry40
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry41
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry42
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry43
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry44
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot40
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot41
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot42
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot43
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot44
import Mathlib.Tactic.FinCases
@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two
local notation "val" => IntegerPolyRootReplay.eval

theorem entryRow4 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0)
    (root : val diagonal z=0) (j : Fin 5) :
    (code 4 j).value (fun k=>val (input k) z)=val (matrixValue 4 j) z:=by
  fin_cases j
  · rw [←Term.at_residue]
    exact entry40Witness.identifies entry40Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry41Witness.identifies entry41Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry42Witness.identifies entry42Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry43Witness.identifies entry43Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry44Witness.identifies entry44Check z (by simpa only [Int.cast_ofNat] using char) root

theorem dotRow4 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0)
    (j : Fin 5) :
    ((matrixValue.map (fun p=>val p z))*(inverseValue.map (fun p=>val p z))) 4 j=(1 : Matrix (Fin 5) (Fin 5) R) 4 j:=by
  rw [←product_value]
  fin_cases j
  · have h:=dot40Witness.identifies dot40Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot41Witness.identifies dot41Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot42Witness.identifies dot42Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot43Witness.identifies dot43Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot44Witness.identifies dot44Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
