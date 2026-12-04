module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoLateData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.Two
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.LateRows
local notation "val" => IntegerPolyRootReplay.eval

def hvArgs : Fin 3→ZP:=![rRes,RegularRows.slopeRes,RegularRows.feedRes]
def hvW : Witness:=⟨[209,802,127,423,501,603,829,66,894,245,432,897,445,437,757,713,337,742,324,54,302,239,245,71,104,450,293,0,336,137,411,24,547,200,264,649,929,79,866,204,926,835,765,486,204,76,859,451,294,13,594,223,142,500,173,119,568,452,737,231,528,565,636,44,908,583,49,252,786,104,136,242,255,629,436,704,173,574,51,864,984,273,486],[-696,-979,-1872,-1888,-1920,-2630,-3258,-3290,-3005,-1642,-2135,-704,-1971,798,-1822,224,-3657,470,-1008,-162,-2653,-1276,-912,746,-1833,-3248,-4449,-4152,-4472,-7080,-5092,-5833,-3394,-5388,-7909,-7332,-5219,-5279,-5122,-8411,-7553,-7115,-7844,-6457,-7059,-6177,-8862,-6739,-9729,-8283,-9313,-7120,-8041,-6159,-10432,-8551,-8402,-7131,-4247,-5950,-6251,-9658,-6774,-9752,-7549,-8872,-7502,-6914,-9394,-8462,-6234,-5868,-2501,-7070,-9454,-9301,-8816,-7464,-9107,-7925,-6830,-6567,-4278,-8837,-6509,-5770,-5289,-4795,-6645,-6034,-6659,-5876,-5818,-3734,-4146,-6254,-5435,-8246,-6191,-3652,-5391,-5756,-6557,-9179,-6597,-6767,-4767,-7865,-7748,-4017,-4122,-4344,-4225,-3513,-6836,-5976,-2766,-3007,-1841,-1849,-1718,-1608,-1148,-1864,-1181,-1371,-780,-1248,340,-1644,-1717,-334,948,941,903,1077,-946,678,174,254,-700,890,-552,-158,205,539,378,159,1420,387,839,306,214,-996,-994,-3,708,1741,370,2220,1416,1229,847,340,29,-168,-294],8589934592⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem hvCheck : hvW.check 1009 diagonal hvRes (hvN.substitute hvArgs)=true:=by decide
theorem hvValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 3→K)
    (hy : ∀i,Presented f q (y i) (val (hvArgs i) B.residue)) :
    Presented f q (hvN.value y) (val hvRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y hvArgs hy hvN hvW hvCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.LateRows
