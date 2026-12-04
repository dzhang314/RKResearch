module

public import RKCert.ReviewedNative.SDIRK8GuardedOneRegularData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
local notation "val" => IntegerPolyRootReplay.eval

def m20Args : Fin 2→ZP:=![adjRes,tRes]
def m20W : Witness:=⟨[],[1,-1,0,0,0,1,1,0,0,-1,0,0,-1,0,0,1,1,0,-1,0,0,1,-1,0,-1,-1,-1,1,-1,1,1,1,-1,0,-1,-1,0,0,-1,1,-1,0,-1,-1,1,0,1,-1,1,1,0,0,1,1,-1,-1,0,0,-1,1,1,-1,-1,-1,-1,1,0,0,0,1,0,0,0,1,0,0,1,1,0,0,-1,1,-1,0,0,0,0,0,0,1],262144⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem m20Check : m20W.check 1009 diagonal m20Res (m20N.substitute m20Args)=true:=by decide
theorem m20Value {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 2→K)
    (hy : ∀i,Presented f q (y i) (val (m20Args i) B.residue)) :
    Presented f q (m20N.value y) (val m20Res B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y m20Args hy m20N m20W m20Check

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
