module

public import RKCert.ReviewedNative.SDIRK8GuardedOneLateData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.LateRows
local notation "val" => IntegerPolyRootReplay.eval

def m40Args : Fin 4→ZP:=![m43Res,m42Res,yRes,m41Res]
def m40W : Witness:=⟨[],[-1,-2,-1,-1,-1,-1,-3,-2,-2,-2,-2,-1,-1,-1,-2,-1,-2,-1,-2,-1,-1,-2,-1,0,-1,-1,-1,-3,-2,-1,-2,-1,-2,-1,-2,-2,-2,-2,-1,-2,-2,-1,-1,-2,-3,-1,-2,-2,-1,-2,-3,-1,-2,-1,-2,-2,-2,-1,-1,-2,-1,-2,-1,-2,-1,-1,-2,-2,-3,-1,-1,-2,-2,-2,-2,-3,-2,-2,-2,-1,-1,-1,-1,-2,-2,-1,-1,-2,-3,-1,-1,-1,-1,-2,-1,-2],524288⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem m40Check : m40W.check 1009 diagonal m40Res (m40N.substitute m40Args)=true:=by decide
theorem m40Value {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 4→K)
    (hy : ∀i,Presented f q (y i) (val (m40Args i) B.residue)) :
    Presented f q (m40N.value y) (val m40Res B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y m40Args hy m40N m40W m40Check

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
