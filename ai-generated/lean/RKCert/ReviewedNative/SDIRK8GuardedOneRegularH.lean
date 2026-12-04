module

public import RKCert.ReviewedNative.SDIRK8GuardedOneRegularData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
local notation "val" => IntegerPolyRootReplay.eval

def hArgs : Fin 2→ZP:=![aResidue,([0,1] : ZP)]
def hW : Witness:=⟨[],[],131072⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem hCheck : hW.check 1009 diagonal hRes (hN.substitute hArgs)=true:=by decide
theorem hValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 2→K)
    (hy : ∀i,Presented f q (y i) (val (hArgs i) B.residue)) :
    Presented f q (hN.value y) (val hRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y hArgs hy hN hW hCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
