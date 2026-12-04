module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two

def entry02Witness : Witness:=⟨[],[0,0,0,0,-1],2048⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem entry02Check : entry02Witness.check 1009 diagonal (matrixValue 0 2) ((code 0 2).substitute input)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
