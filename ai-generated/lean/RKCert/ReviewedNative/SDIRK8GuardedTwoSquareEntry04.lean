module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two

def entry04Witness : Witness:=⟨[],[],32⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem entry04Check : entry04Witness.check 1009 diagonal (matrixValue 0 4) ((code 0 4).substitute input)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
