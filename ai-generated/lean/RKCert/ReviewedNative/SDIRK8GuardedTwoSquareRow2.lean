module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry20
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry21
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry22
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry23
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry24
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot20
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot21
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot22
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot23
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot24
import Mathlib.Tactic.FinCases
@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two
local notation "val" => IntegerPolyRootReplay.eval

theorem entryRow2 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0)
    (root : val diagonal z=0) (j : Fin 5) :
    (code 2 j).value (fun k=>val (input k) z)=val (matrixValue 2 j) z:=by
  fin_cases j
  · rw [←Term.at_residue]
    exact entry20Witness.identifies entry20Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry21Witness.identifies entry21Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry22Witness.identifies entry22Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry23Witness.identifies entry23Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry24Witness.identifies entry24Check z (by simpa only [Int.cast_ofNat] using char) root

theorem dotRow2 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0)
    (j : Fin 5) :
    ((matrixValue.map (fun p=>val p z))*(inverseValue.map (fun p=>val p z))) 2 j=(1 : Matrix (Fin 5) (Fin 5) R) 2 j:=by
  rw [←product_value]
  fin_cases j
  · have h:=dot20Witness.identifies dot20Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot21Witness.identifies dot21Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot22Witness.identifies dot22Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot23Witness.identifies dot23Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot24Witness.identifies dot24Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
