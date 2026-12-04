module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawQ0Fit
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reuse the fixed-section guard and packed-transfer proof for
the remaining signed cofactors. Cancellation comes later. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker Polynomial
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ConstantColumns

def actualQExpr (i : Fin 4) : Packing.Expr :=
  fixedFirst 1 (archiveRawQCircuit 559 i)

def compareQExpr (coeffs carry : ZP) : Packing.Expr :=
  .plus (.times guardExpr (.atom coeffs)) (.coeff 1031 (.atom carry))

theorem archive_raw_Q_g1_fit_of_check (i : Fin 4) (coeffs carry : ZP)
    (h : Packing.equalCheck rawBase (actualQExpr i) (compareQExpr coeffs carry)=true) :
    archivedRawClockCofactors (1:(ZMod 1031)[X]) 559 X i=
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) X *
        IntegerPolyRootReplay.eval coeffs (X:(ZMod 1031)[X]) := by
  let x : (ZMod 1031)[X] := X
  have checked := Packing.eq_of_packed x h
  have lhs : Packing.read x (actualQExpr i) =
      archivedRawClockCofactors (1:(ZMod 1031)[X]) 559 x i := by
    simpa only [actualQExpr,fixedFirst_value,Int.cast_one,x] using
      (archive_raw_Q_circuit_g1_1031 i).symm
  have hguard : Packing.read x guardExpr =
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) x := by
    rw [C_1,C_ofNat]
    simp only [guardExpr,Packing.read,IntegerPolyRootReplay.eval,
      Int.cast_mul,Int.cast_pow,Int.cast_zero,Int.cast_ofNat,Int.cast_neg,
      mul_zero,add_zero,zero_add,archiveSectionGuard,rearGuard]
    ring
  have p0 : (1031:(ZMod 1031)[X])=0 := by
    calc
      _ = C (1031:ZMod 1031) := by rw [map_ofNat]
      _ = 0 := by rw [show (1031:ZMod 1031)=0 by decide,map_zero]
  have rhs : Packing.read x (compareQExpr coeffs carry) =
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) x *
        IntegerPolyRootReplay.eval coeffs x := by
    change Packing.read x guardExpr * IntegerPolyRootReplay.eval coeffs x +
      ((1031:ℤ): (ZMod 1031)[X])*IntegerPolyRootReplay.eval carry x=_
    rw [hguard,Int.cast_ofNat,p0,zero_mul,add_zero]
  exact lhs.symm.trans (checked.trans rhs)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit
