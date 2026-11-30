
module

public import BetaCloneFrame
public import BetaEtaDirectCode
public import DecoderSemantics

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar Cards ERKShort
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 140000

theorem etaXExactValue : etaRead 0=v 687/v 3840 := by
  have e : v 4135=v 687/v 3840 := (divRep (immediate 687) (immediate 3840)) _ etaXExactGraph
  have ea : etaRead 0=v 4135 := by
    change v etaIds[0]! =v 4135
    rw [etaActualXId]
  exact ea.trans e

theorem etaOldXExactValue : qβ 0 2 13=v 687 := by
  have h := congrFun (qβ_old 2) (13:Fin 17)
  have d : Donor.q (2-1) 13=v 687 := by
    simp only [Donor.q,Donor.oldRead,Donor.qRaw,show (13:Fin 17).val=13 from rfl,
      ite_eq_left (by decide : 13<14),show (2:Nat)-1=1 by decide,etaOldXDonorRead]
  exact h.trans d

#print axioms etaXExactValue
#print axioms etaOldXExactValue
end ERKPhysical.BetaTables
