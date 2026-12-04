module

public import RKCert.ReviewedNative.SDIRK8GuardedOneLateData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.LateRows
local notation "val" => IntegerPolyRootReplay.eval

def rArgs : Fin 3→ZP:=![h10Residue,aResidue,h10aResidue]
def rW : Witness:=⟨[31,128,513,36,385,174,614,170,103,492,284,929,56,268,408,758,475,352,909,932,31,925,669,444,975,282,725,10,59,316,539,908,463,938,263,338,627,184,93,592,720,214,337,678,550,850,500,50,468,612,773,732,194,462,914,790,479,423,699,139,983,679,668,29,688,600,370,119,565,170,706,961,401,742,543,902,325,139,73,148,300,213,765,701,639,900,827,257,657,846,508,811,269,41,579],[-39,-2,111,-301,-106,21,-269,-40,-91,398,-421,340,-191,-200,621,146,39,534,1298,1205,-210,1711,1639,-68,604,1018,2280,213,830,1216,-1166,566,117,292,1793,1713,1493,1329,979,2369,-175,-111,-850,-183,-1179,-2126,504,-867,-191,481,-622,-1254,-382,-279,239,-414,1406,-368,-487,297,1243,292,-58,779,337,132,-425,444,2720,2247,2117,2199,796,124,-150,1635,139,1118,2922,-1571,1765,1433,-1631,209,-53,-776,2297,-509,1824,1430,2809,0,1922,1027,-206,-1960,-1583,-2845,-1014,238,-383,2831,685,778,2127,612,983,873,1033,-633,-862,-750,-812,-1403,-1201,-1433,-4196,-2335,-667,-110,-1257,-167,-792,-2323,-1308,-2749,-1256,-454,-2279,-275,-1641,-2089,-102,728,-2356,-176,-174,137,762,1936,1184,648,1043,1124,373,343,-1630,-6,222,231,2114,1090,-465,1152,51,36,233,-317,-548,-1034,-1576,-1584,-2826,-1994,-2592,-1951,-2644,-1190,-1569,196,-357,277,-223,136,-1336,-804,-831,-119,-208,84,-804,-489,-1139,-836,-710,-759,-701,-318,-405,201,261],8589934592⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem rCheck : rW.check 1009 diagonal rRes (rN.substitute rArgs)=true:=by decide
theorem rValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 3→K)
    (hy : ∀i,Presented f q (y i) (val (rArgs i) B.residue)) :
    Presented f q (rN.value y) (val rRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y rArgs hy rN rW rCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
