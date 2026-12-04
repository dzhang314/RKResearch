module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two

def dot02JChunk0 : ZP:=[0,0,912,1528,1774,2377,1967,1079,1736,2144,2079,2614,2169,2246,2535,2370,1999,1338,1598,1341,1299,2225,1214,1360,2663,2007,1877,1693,2047,1768,2104,2382,2063,1108,1733,2353,1003,2493,1509,1767,1904,2233,2498,1808,1981,1632,1660,1349]
def dot02JChunk1 : ZP:=[1747,435,1783,1364,808,1008,2056,2220,785,2659,2043,1844,2293,1486,713,2139,1030,2221,2335,1106,1738,2579,2265,1438,2577,2254,1090,1500,1424,1927,1516,1983,1531,1895,1279,1060,2028,2571,1896,971]
def dot02Witness : Witness:=⟨[0,0,529,63],(dot02JChunk0++dot02JChunk1),536870912⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot02Check : dot02Witness.check 1009 diagonal [] (productExpr matrixValue inverseValue 0 2)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
