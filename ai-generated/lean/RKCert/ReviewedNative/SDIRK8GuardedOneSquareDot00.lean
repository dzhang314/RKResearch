module

public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.One

def dot00JChunk0 : ZP:=[411,245,853,1476,2976,2313,3559,2538,2707,2379,2799,3262,1920,2200,1905,2135,2769,3551,2917,2720,4175,3418,3308,2756,2252,2420,2730,2699,2706,3283,2133,2974,2560,3143,1398,3994,3465,2468,3168,2625,1429,2228,2344,2758,2803,2429,2770,3216]
def dot00JChunk1 : ZP:=[3877,4108,3504,2913,2029,2699,2239,2171,2773,3090,3221,2385,2859,3265,3392,2640,1145,2505,829,2155,3250,2968,2702,2007,2620,2051,1887,2989,1810,1084,2762,2540,1845,3048,2947,3597,3347,2953,2601,1864,2631,3408,3447,3650,3212,2463,2204,2285]
def dot00JChunk2 : ZP:=[2899,2555,1778,1082]
def dot00Witness : Witness:=⟨[725,365,249,834],(dot00JChunk0++dot00JChunk1++dot00JChunk2),536870912⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot00Check : dot00Witness.check 1009 diagonal [1] (productExpr matrixValue inverseValue 0 0)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
