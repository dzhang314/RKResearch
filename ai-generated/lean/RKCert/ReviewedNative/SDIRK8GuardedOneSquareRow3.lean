module

public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareEntry30
public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareEntry31
public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareEntry32
public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareEntry33
public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareEntry34
public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareDot30
public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareDot31
public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareDot32
public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareDot33
public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareDot34
import Mathlib.Tactic.FinCases
@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.One
local notation "val" => IntegerPolyRootReplay.eval

theorem entryRow3 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0)
    (root : val diagonal z=0) (j : Fin 5) :
    (code 3 j).value (fun k=>val (input k) z)=val (matrixValue 3 j) z:=by
  fin_cases j
  · rw [←Term.at_residue]
    exact entry30Witness.identifies entry30Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry31Witness.identifies entry31Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry32Witness.identifies entry32Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry33Witness.identifies entry33Check z (by simpa only [Int.cast_ofNat] using char) root
  · rw [←Term.at_residue]
    exact entry34Witness.identifies entry34Check z (by simpa only [Int.cast_ofNat] using char) root

theorem dotRow3 {R : Type*} [CommRing R] (z : R) (char : (1009:R)=0) (root : val diagonal z=0)
    (j : Fin 5) :
    ((matrixValue.map (fun p=>val p z))*(inverseValue.map (fun p=>val p z))) 3 j=(1 : Matrix (Fin 5) (Fin 5) R) 3 j:=by
  rw [←product_value]
  fin_cases j
  · have h:=dot30Witness.identifies dot30Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot31Witness.identifies dot31Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot32Witness.identifies dot32Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot33Witness.identifies dot33Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h
  · have h:=dot34Witness.identifies dot34Check z (by simpa only [Int.cast_ofNat] using char) root
    simpa [IntegerPolyRootReplay.eval,Matrix.one_apply] using h

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
