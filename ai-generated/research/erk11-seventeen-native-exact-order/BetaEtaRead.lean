module

public import BetaEtaValues

public import BetaCloneFrame
public import BetaEtaDirectCode
public import DecoderSemantics

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar Cards ERKShort
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 140000

theorem newAlphaX1 : alphaβ 0 1=v 3840 := by
  change v (wID 1 1 8)=_
  rw [etaAlphaReceipt0.1]
theorem newAlphaY1 : alphaβ 1 1=v 4936 := by
  change v (wID 2 1 9)=_
  rw [etaAlphaReceipt1.1]

theorem nativeAlphaX1NZ : alphaβ 0 1≠0 := by
  rw [newAlphaX1]
  exact nz_sound alphaXNonzeroCode
theorem nativeAlphaY1NZ : alphaβ 1 1≠0 := by
  rw [newAlphaY1]
  exact nz_sound alphaYNonzeroCode

theorem literalEtaX1 : etaRead 0*alphaβ 0 1=qβ 0 2 13 :=
  (congrArg₂ (·*·) etaXExactValue newAlphaX1).trans
    ((div_mul_cancel₀ _ (nz_sound alphaXNonzeroCode)).trans etaOldXExactValue.symm)

theorem literalEtaY1 : etaRead 1*alphaβ 1 1=qβ 1 2 14 := by
  have e : v 5293=v 3985/v 4936 := (divRep (immediate 3985) (immediate 4936)) _ etaYExactGraph
  have ea : etaRead 1=v 5293 := by
    change v etaIds[1]! =v 5293
    rw [etaActualYId]
  have H : qβ 1 2 14=v 3985 := by
    change v (((BIDs[1]!)[1]!)[14]!)=v 3985
    rw [etaNumerBeforeY]
  calc
    etaRead 1*alphaβ 1 1=(v 3985/v 4936)*v 4936 :=
      congrArg₂ (·*·) (ea.trans e) newAlphaY1
    _=v 3985 := div_mul_cancel₀ _ (nz_sound alphaYNonzeroCode)
    _=_ := H.symm

theorem nonzeroPairTap : A 13 12≠0 := by
  change v ((idsA[13]!)[12]!)≠0
  rw [physicalPairTap]
  exact nz_sound pairTapNonzeroCode

#print axioms literalEtaX1
#print axioms literalEtaY1
end ERKPhysical.BetaTables

