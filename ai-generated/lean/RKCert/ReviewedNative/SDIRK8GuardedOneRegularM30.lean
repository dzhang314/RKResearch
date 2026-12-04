module

public import RKCert.ReviewedNative.SDIRK8GuardedOneRegularData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
local notation "val" => IntegerPolyRootReplay.eval

def m30Args : Fin 3→ZP:=![m32Res,hRes,m31Res]
def m30W : Witness:=⟨[],[-1,-2,-1,-1,-1,-1,0,-2,-2,-1,0,-1,-2,-1,-1,-1,-1,-2,-2,-1,-1,0,-1,0,-1,-1,-1,0,-2,-2,-1,-1,-1,-1,-1,0,-1,0,-2,-1,-1,-1,-1,-1,-1,-1,-1,0,-1,-1,-2,0,-1,-1,-1,-2,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-2,-1,-2,0,-2,-1,-1,0,-2,-1,-1,-1,-2,-1,-2,-2,-1,-1,0,-1,0,-1,-1,-1,-1,0,-1,0,-1,-2],524288⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem m30Check : m30W.check 1009 diagonal m30Res (m30N.substitute m30Args)=true:=by decide
theorem m30Value {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 3→K)
    (hy : ∀i,Presented f q (y i) (val (m30Args i) B.residue)) :
    Presented f q (m30N.value y) (val m30Res B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y m30Args hy m30N m30W m30Check

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
