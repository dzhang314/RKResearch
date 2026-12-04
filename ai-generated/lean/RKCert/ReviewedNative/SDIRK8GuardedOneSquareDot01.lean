module

public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.One

def dot01JChunk0 : ZP:=[0,0,540,1653,2062,2140,2662,2357,2742,3176,2929,2261,1765,2235,1473,2119,2406,2438,2967,2220,2579,1881,3175,2713,1084,2149,1709,1807,3007,3332,2690,2911,2193,1659,1858,2453,1573,3460,2688,2156,2703,2028,1386,1945,2498,1773,2767,2627]
def dot01JChunk1 : ZP:=[3129,2912,2305,3069,2163,2387,2011,3167,2907,2057,1993,3307,1731,2867,2552,2573,3193,1924,2756,2959,1006,1877,3091,2684,2454,2706,2038,1677,1369,1330,2962,1785,1811,2663,2754,3213,2934,2443,2823,2482,2845,2106,2746,4089,1376,2314,2165,2698]
def dot01JChunk2 : ZP:=[2168,2921,2498,1492]
def dot01Witness : Witness:=⟨[0,0,801,912],(dot01JChunk0++dot01JChunk1++dot01JChunk2),536870912⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot01Check : dot01Witness.check 1009 diagonal [] (productExpr matrixValue inverseValue 0 1)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
