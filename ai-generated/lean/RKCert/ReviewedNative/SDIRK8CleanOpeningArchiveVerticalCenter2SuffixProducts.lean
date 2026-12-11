module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot
import Mathlib.Tactic.Ring

@[expose] public section

/-! Three once-only coefficient products give the entire shared
two-mark suffix at every index and on every terminal sequence.
Each product has its own short-block integer congruence. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
open SmallProjectiveCubicCut
open NormalizedTable VerticalCenter2Suffix ArchiveQ0
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def pr0 : List ZP := [
  [505,48,54,736,989,884],
  [648,889,685,1028,629,822],
  [259,917,150,260,352,917],
  [882,284,210,393,19,736],
  [912,5,974]
]
private def pq0 : List ZP := [
  [99,765,980,824,219,815],
  [85,775,922,37,445,210],
  [995,882,420,859,1023,426],
  [194,731,757,825,94,631],
  [830,956,527,175,418,904],
  [114,320,180,258,639,369],
  [830,151,637,357]
]
private def pc0 : List ZP := [
  [-92,-762,-1397,-1877,-1724,-1971],
  [-1284,-2365,-3498,-3473,-3864,-3555],
  [-3623,-4370,-5515,-5267,-6334,-4992],
  [-6378,-7168,-6990,-8245,-7489,-8351],
  [-8341,344957423,1059826382,3003090591,6343301528,11379620652],
  [19061119855,28009933673,39638887938,52674065037,67562645493,84029018645],
  [101219086672,119582809515,138593198861,158956018753,179695905420,201268426163],
  [223133114349,242907955525,261341192323,276005494978,287367278876,294199806291],
  [295750354263,292180007700,284695767793,274038612979,260788082752,245628107539],
  [228997121659,210197576377,190553310537,169965949307,148104205808,125712568435],
  [102756113548,81081392368,61472412672,44485025572,30252133472,19268781102],
  [11658771177,6074424253,2983521113,1429137146,415451760]
]
private theorem check_pr0 :
    checkedModBlocks 72057594037927936 1031 (.times leftDExpr rightDExpr)
      VerticalCenter2Record.complementBlocks pr0 pq0 pc0=true := by decide


def pr1 : List ZP := [
  [700,501,234,787,357,216],
  [821,4,186,276,501,59],
  [547,619,70,618,666,250],
  [650,413,204,581,786,742],
  [143,228,338]
]
private def pq1 : List ZP := [
  [617,267,16,571,602,100],
  [539,985,498,336,1006,944],
  [862,878,245,91,129,658],
  [48,449,269,488,196,527],
  [429,712,426,308,834,99],
  [254,894,10,402,1019,767],
  [709,663,967,678,260]
]
private def pc1 : List ZP := [
  [-571,-589,-583,-1037,-1040,-873],
  [-1891,-2372,-2209,-2917,-3301,-3459],
  [-4136,-5191,-4558,-4291,-4609,-5389],
  [-5461,-6234,-6259,-6050,-5591,-6540],
  [-6800,344959807,1010393436,3319511595,7303031006,14451977369],
  [24792934596,38145956641,56176995426,76455606427,101778147099,128341153857],
  [158357847736,189583523855,221858283505,256750163104,293207401490,332349677041],
  [370748032516,407988180253,442762743617,473241718422,499715195805,517606059367],
  [526515015250,527799516124,520590927762,507989292064,488043953755,464289004854],
  [435754321761,404788972715,371532138533,335655408958,299121279773,258818493646],
  [218851844382,180269865508,143200950907,108545815125,78606634560,54320324246],
  [34497806465,20720538224,11481112814,5488853647,2087245066,525005820]
]
private theorem check_pr1 :
    checkedModBlocks 72057594037927936 1031 (.plus (.times leftDExpr rightNExpr) (.times leftNExpr rightDExpr))
      VerticalCenter2Record.complementBlocks pr1 pq1 pc1=true := by decide


def pr2 : List ZP := [
  [279,989,868,872,806,856],
  [864,47,437,796,209,389],
  [289,466,507,232,878,1013],
  [646,128,302,346,179,535],
  [606,337,483]
]
private def pq2 : List ZP := [
  [757,320,998,1009,115,708],
  [436,184,753,604,646,207],
  [56,703,569,920,649,364],
  [576,20,843,301,194,811],
  [6,869,161,544,54,506],
  [573,117,828,982,319,110],
  [305,881,735,636,668,916]
]
private def pc2 : List ZP := [
  [-700,-716,-1616,-2094,-1533,-1981],
  [-2199,-1984,-3392,-4092,-3622,-4381],
  [-3279,-3911,-4444,-5208,-6226,-5865],
  [-5856,-5733,-6441,-6604,-7415,-7823],
  [-7212,-7711,82343114,494486810,1495311274,3596168448],
  [7040980704,12060790008,18705920659,26582508595,36710163388,47982735868],
  [60959126907,74189067671,87900435320,103169943716,118452993652,136412550665],
  [152985076985,170819873719,186504415830,202068239711,216372353587,226894197116],
  [234691347205,237175904814,238050610093,234057194670,227527687422,218292241732],
  [206668729585,193731293601,179102567428,164567190190,147589162549,130538736823],
  [113635649985,96485107124,78958588690,62057463976,46941199027,33499091980],
  [22686184047,14290707693,8134447844,4091037517,1681614566,484765890],
  [109554060]
]
private theorem check_pr2 :
    checkedModBlocks 72057594037927936 1031 (.times leftNExpr rightNExpr)
      VerticalCenter2Record.complementBlocks pr2 pq2 pc2=true := by decide

theorem actual_suffix_products {S : Type*} [CommRing S] (f : PointField→+*S) (g : S)
    (root : IntegerPolyRootReplay.eval VerticalCenter2Record.monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:S) (2:S)
    (p 3).z*(p 4).z=IntegerPolyRootReplay.eval pr0.flatten g ∧
      ((p 3).z*(p 4).x+(p 3).x*(p 4).z)=IntegerPolyRootReplay.eval pr1.flatten g ∧
      (p 3).x*(p 4).x=IntegerPolyRootReplay.eval pr2.flatten g := by
  obtain ⟨lN,lD,rN,rD⟩:=actual_middle_exprs f g
  dsimp only
  rw [lN,lD,rN,rD]
  exact ⟨read_mod_blocks g root (prime_int_zero f) check_pr0,
    read_mod_blocks g root (prime_int_zero f) check_pr1,
    read_mod_blocks g root (prime_int_zero f) check_pr2⟩

theorem read_suffix_products {S : Type*} [CommRing S] (g : S) (p : Fin 6→Pair S)
    (t : ℕ→S) (j : ℕ) :
    readSuffix g p t j=
      ((j+1:ℕ):S)*((j+2:ℕ):S)*((p 3).z*(p 4).z)*t (j+2)-
      ((j+1:ℕ):S)*((p 3).z*(p 4).x+(p 3).x*(p 4).z)*t (j+1)+
      (p 3).x*(p 4).x*t j := by
  simp [readSuffix,suffixWord,readTerminal,Nat.add_assoc]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
