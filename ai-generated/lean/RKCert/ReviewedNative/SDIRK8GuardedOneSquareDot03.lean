module

public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.One

def dot03JChunk0 : ZP:=[0,0,612,935,2020,1772,2216,1868,1682,2061,2325,1528,2185,1931,1614,2248,697,2836,3067,3052,1697,1989,2637,2218,2576,1349,1212,2113,1337,2456,2638,1763,1830,1581,2425,1197,1518,2281,2742,1401,2249,2241,1886,1543,1071,1569,1767,2230]
def dot03JChunk1 : ZP:=[3273,1649,2168,2501,2433,1183,1435,1591,1888,1559,2235,1299,1666,1968,2371,1440,2654,3085,2060,3042,1249,2642,2138,2276,1591,2502,2192,1315,1855,1362,1775,1837,1891,2342,1757,3032,2169,3042,2118,1817,1616,2334,1949,1385,2595,2654,1797,1472]
def dot03JChunk2 : ZP:=[2001,2251,1956,909]
def dot03Witness : Witness:=⟨[0,0,387,646],(dot03JChunk0++dot03JChunk1++dot03JChunk2),536870912⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot03Check : dot03Witness.check 1009 diagonal [] (productExpr matrixValue inverseValue 0 3)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
