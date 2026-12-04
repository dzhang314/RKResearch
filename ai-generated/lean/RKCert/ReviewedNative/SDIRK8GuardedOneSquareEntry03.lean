module

public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.One

def entry03Witness : Witness:=⟨[],[],32⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem entry03Check : entry03Witness.check 1009 diagonal (matrixValue 0 3) ((code 0 3).substitute input)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
