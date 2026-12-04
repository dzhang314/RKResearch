module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry10
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry11
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry12
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry13
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry14
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot10
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot11
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot12
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot13
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot14
import Mathlib.Tactic.FinCases
@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two
local notation "val" => IntegerPolyRootReplay.eval

theorem entryRow1 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0)
    (root : val diagonal z=0) (j : Fin 5) :
    (code 1 j).value (fun k=>val (input k) z)=val (matrixValue 1 j) z:=by
  fin_cases j
  · rw [←Term.at_residue]
    exact entry10Witness.identifies entry10Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry11Witness.identifies entry11Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry12Witness.identifies entry12Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry13Witness.identifies entry13Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry14Witness.identifies entry14Check z (by simpa only [Int.cast_ofNat] using char) root

theorem dotRow1 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0)
    (j : Fin 5) :
    ((matrixValue.map (fun p=>val p z))*(inverseValue.map (fun p=>val p z))) 1 j=(1 : Matrix (Fin 5) (Fin 5) R) 1 j:=by
  rw [←product_value]
  fin_cases j
  · have h:=dot10Witness.identifies dot10Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot11Witness.identifies dot11Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot12Witness.identifies dot12Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot13Witness.identifies dot13Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot14Witness.identifies dot14Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
