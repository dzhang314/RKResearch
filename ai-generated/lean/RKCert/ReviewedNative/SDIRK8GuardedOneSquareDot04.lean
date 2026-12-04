module

public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.One

def dot04JChunk0 : ZP:=[0,0,1112,1066,1227,1894,1948,1885,1920,2490,1338,993,1649,2143,1717,1287,1952,2493,2487,1708,2167,1384,1953,2492,1815,2570,2642,1790,2381,1681,2466,1817,1859,1514,1531,1536,2308,1614,2653,2826,1672,1577,1899,1231,2005,2785,2564,1834]
def dot04JChunk1 : ZP:=[2028,1869,2271,2485,1429,1666,756,1843,2364,1058,1880,951,2462,2604,1778,1516,1870,1817,2160,1737,2068,1816,2030,1228,2551,2255,2766,1329,2364,2197,2573,2307,2117,1639,1260,1803,2174,2705,1753,2956,1929,1178,2000,2814,2231,2365,1757,1084]
def dot04JChunk2 : ZP:=[1892,2192,2143,489]
def dot04Witness : Witness:=⟨[0,0,550,217],(dot04JChunk0++dot04JChunk1++dot04JChunk2),536870912⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot04Check : dot04Witness.check 1009 diagonal [] (productExpr matrixValue inverseValue 0 4)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
