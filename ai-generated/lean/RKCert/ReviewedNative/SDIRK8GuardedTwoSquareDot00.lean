module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two

def dot00JChunk0 : ZP:=[431,816,1074,1993,2406,2118,1694,3095,1904,3199,2828,2800,4185,4066,2598,2537,1394,2221,1610,2664,1789,1910,3046,1973,2087,1733,3325,2610,3128,2525,3205,2182,3542,3346,1801,3415,3413,3013,2690,3288,3222,3286,2405,2278,1758,2337,2596,3034]
def dot00JChunk1 : ZP:=[2959,1695,1659,744,1885,1916,2296,2712,3165,3823,3093,2993,1641,2842,2518,1920,3414,4085,3304,4847,4287,3981,2480,3393,4088,3082,2193,2383,3463,2817,3178,2628,3220,2349,4398,2523,3055,2691,2138,317]
def dot00Witness : Witness:=⟨[906,915,922,212],(dot00JChunk0++dot00JChunk1),536870912⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot00Check : dot00Witness.check 1009 diagonal [1] (productExpr matrixValue inverseValue 0 0)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
