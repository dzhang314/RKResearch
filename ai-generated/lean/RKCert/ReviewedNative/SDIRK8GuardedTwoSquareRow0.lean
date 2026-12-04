module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry00
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry01
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry02
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry03
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareEntry04
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot00
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot01
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot02
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot03
public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareDot04
import Mathlib.Tactic.FinCases
@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two
local notation "val" => IntegerPolyRootReplay.eval

theorem entryRow0 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0)
    (root : val diagonal z=0) (j : Fin 5) :
    (code 0 j).value (fun k=>val (input k) z)=val (matrixValue 0 j) z:=by
  fin_cases j
  · rw [←Term.at_residue]
    exact entry00Witness.identifies entry00Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry01Witness.identifies entry01Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry02Witness.identifies entry02Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry03Witness.identifies entry03Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry04Witness.identifies entry04Check z (by simpa only [Int.cast_ofNat] using char) root

theorem dotRow0 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0)
    (j : Fin 5) :
    ((matrixValue.map (fun p=>val p z))*(inverseValue.map (fun p=>val p z))) 0 j=(1 : Matrix (Fin 5) (Fin 5) R) 0 j:=by
  rw [←product_value]
  fin_cases j
  · have h:=dot00Witness.identifies dot00Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot01Witness.identifies dot01Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot02Witness.identifies dot02Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot03Witness.identifies dot03Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot04Witness.identifies dot04Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
