module

public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.One

def dot02JChunk0 : ZP:=[0,0,1344,1844,2052,2521,3038,3719,3420,2112,2333,1845,3260,2087,1782,1598,2657,2879,3658,3229,2835,2478,2232,2485,2845,2864,2768,2958,3180,3051,2415,2499,2559,2977,2807,2174,2602,2184,2649,2661,2537,2659,1938,1647,1389,2923,2599,3679]
def dot02JChunk1 : ZP:=[3198,3830,3582,2698,2038,1964,2712,2014,3367,1822,1972,3164,1926,3273,2831,1380,3240,1628,2238,1370,2415,2037,3485,2799,2009,2016,2045,1198,2322,1444,2056,1410,2862,2508,2696,2654,3094,3184,2591,1812,1617,2114,3138,4155,1997,2189,2632,2204]
def dot02JChunk2 : ZP:=[2070,2643,1815,1175]
def dot02Witness : Witness:=⟨[0,0,924,982],(dot02JChunk0++dot02JChunk1++dot02JChunk2),536870912⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot02Check : dot02Witness.check 1009 diagonal [] (productExpr matrixValue inverseValue 0 2)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
