module

public import Init

/-! Original integer moment and norm/unit checks for all possible fixed head/end coincidences. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SilentEighthLowerOrdinaryClockCount
set_option maxRecDepth 20000
abbrev K := List Int
def get (x : K) (i : Nat) : Int := x[i]?.getD 0
def add (a b : K) : K := (List.range 6).map fun i => get a i + get b i
def neg (a : K) : K := a.map Int.neg
def mul (a b : K) : K := Id.run do
  let mut s : K := [0,0,0,0,0,0]
  for i in List.range 6 do
    for j in List.range 6 do
      let z := i/3+j/3
      let u := i%3+j%3
      let w := get a i * get b j * (if z=2 then 2 else 1)
      let c : K := if u=0 then [1,0,0] else if u=1 then [0,1,0]
              else if u=2 then [0,0,1] else if u=3 then [-2,1,4] else [-8,2,17]
      s := add s ((List.range 6).map fun k => if k/3=z%2 then w*get c (k%3) else 0)
  return s
def gate (m0 m1 m2 h a : K) (n : Int) : Bool :=
  (add (mul m0 m2) (neg (mul m1 m1)) == h) &&
  (mul h a == [n,0,0,0,0,0]) && decide (n≠0)
def arithmeticALastm0 : K := [8337, -9345, 2660, 5838, -6825, 1680]
def arithmeticALastm1 : K := [1190, -1575, 630, 791, -1302, 280]
def arithmeticALastm2 : K := [296, -420, 238, 164, -462, 28]
def arithmeticALasth : K := [3993654, -7518714, 1240841, 2836596, -5320994, 849730]
def arithmeticALastadj : K := [38987971090687421520484153590, -70839371543222260121664049900, 14882213344029595886363162590, -27568411622041816708606055800, 50091277361407169146075594680, -10523394669224041028174428160]
theorem arithmeticALast : gate arithmeticALastm0 arithmeticALastm1 arithmeticALastm2 arithmeticALasth arithmeticALastadj (-322172258086966803490856711900) = true := by decide
def arithmeticANinthm0 : K := [8239, -1624, -581, 5516, -1330, -112]
def arithmeticANinthm1 : K := [1162, -364, 42, 651, -448, 77]
def arithmeticANinthm2 : K := [266, -57, 139, 90, -227, 26]
def arithmeticANinthh : K := [1872990, -1875524, -751254, 983248, -1238944, 171584]
def arithmeticANinthadj : K := [290951665849949558860328796160, -527130503604558426457870827520, 110692723556318815387145420800, -205733610830012269708483297280, 372737799037862724477905797120, -78271652580544072090021969920]
theorem arithmeticANinth : gate arithmeticANinthm0 arithmeticANinthm1 arithmeticANinthm2 arithmeticANinthh arithmeticANinthadj (433601388060970589108312473600) = true := by decide
def arithmeticBLastm0 : K := [19992, -11760, 1680, 14112, -8400, 1120]
def arithmeticBLastm1 : K := [2268, -1260, 280, 1582, -966, 140]
def arithmeticBLastm2 : K := [432, -84, 112, 286, -126, 28]
def arithmeticBLasth : K := [7421736, -3990224, 298984, 5249664, -2822064, 207760]
def arithmeticBLastadj : K := [-4942097550536011032636686336, 9688725517601744031029133312, -2058340343713381243990835200, 3494599238936137509279105024, -6850960012366762268226224128, 1455464332551668851547570176]
theorem arithmeticBLast : gate arithmeticBLastm0 arithmeticBLastm1 arithmeticBLastm2 arithmeticBLasth arithmeticBLastadj (140544493003221265061433573376) = true := by decide
def arithmeticBNinthm0 : K := [20202, -2723, -560, 14098, -2051, -238]
def arithmeticBNinthm1 : K := [2436, -490, -70, 1638, -476, -77]
def arithmeticBNinthm2 : K := [538, -14, 32, 348, -136, -90]
def arithmeticBNinthh : K := [9036580, -1348186, -913416, 6144992, -890736, -141554]
def arithmeticBNinthadj : K := [6548865802013629219076433180160, -12179089656668065298816762910720, 2567694838855695276083990233600, -4630759263106817005029728913280, 8611915585023390454377274046720, -1815632509957512592198401915520]
theorem arithmeticBNinth : gate arithmeticBNinthm0 arithmeticBNinthm1 arithmeticBNinthm2 arithmeticBNinthh arithmeticBNinthadj (-262650184633482227086512075622400) = true := by decide
def starALastm0 : K := [-168, 315, -280, -42, 735, 0]
def starALastm1 : K := [-154, 210, -210, -28, 483, 140]
def starALastm2 : K := [-68, 84, -112, 24, 336, 168]
def starALasth : K := [387884, -7700, -875014, -145040, 102228, 248080]
def starALastadj : K := [1759399730558831567613333696, 837768022252453371693102720, -306487095247920689249046592, -1269139060332291289839815040, -632153737634664232320256000, 227850244005773870551534464]
theorem starALast : gate starALastm0 starALastm1 starALastm2 starALasth starALastadj (-3724852975738323030483657805568) = true := by decide
def starANinthm0 : K := [-56, 56, -56, 266, 140, -322]
def starANinthm1 : K := [-70, 84, -14, 168, 182, -210]
def starANinthm2 : K := [-28, 76, 48, 160, 172, -128]
def starANinthh : K := [80444, 9688, -172844, 108808, -9632, -232568]
def starANinthadj : K := [22236210928587724882444288, -65210723148399609886801920, 14501416070950406836453376, -16900269361606284378898432, 43282701791029223071940608, -9498690021004600875941888]
theorem starANinth : gate starANinthm0 starANinthm1 starANinthm2 starANinthh starANinthadj (-107422513496780833672140947456) = true := by decide
def starBLastm0 : K := [-168, 315, -280, 42, -735, 0]
def starBLastm1 : K := [-154, 210, -210, 28, -483, -140]
def starBLastm2 : K := [-68, 84, -112, -24, -336, -168]
def starBLasth : K := [387884, -7700, -875014, 145040, -102228, -248080]
def starBLastadj : K := [1759399730558831567613333696, 837768022252453371693102720, -306487095247920689249046592, 1269139060332291289839815040, 632153737634664232320256000, -227850244005773870551534464]
theorem starBLast : gate starBLastm0 starBLastm1 starBLastm2 starBLasth starBLastadj (-3724852975738323030483657805568) = true := by decide
def starBNinthm0 : K := [-56, 56, -56, -266, -140, 322]
def starBNinthm1 : K := [-70, 84, -14, -168, -182, 210]
def starBNinthm2 : K := [-28, 76, 48, -160, -172, 128]
def starBNinthh : K := [80444, 9688, -172844, -108808, 9632, 232568]
def starBNinthadj : K := [22236210928587724882444288, -65210723148399609886801920, 14501416070950406836453376, 16900269361606284378898432, -43282701791029223071940608, 9498690021004600875941888]
theorem starBNinth : gate starBNinthm0 starBNinthm1 starBNinthm2 starBNinthh starBNinthadj (-107422513496780833672140947456) = true := by decide
end RKCert.Portable.SDIRK8SilentEighthLowerOrdinaryClockCount
end
