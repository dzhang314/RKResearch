module

public import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker KroneckerSource
local infixl:65 " ⊞ " => Circuit.add
local infixl:70 " ⊠ " => Circuit.mul

/-- Canonical equal-opening primitive carrier, in ascending opening and
diagonal degrees. This is not a quadratic stage defect. -/
def carrierData : List ZP := [[-12,264,-1728,3456],[60,-1488,11952,-36864,34560],[-119,3410,-33576,141216,-240000,115200],[120,-4018,48000,-260160,647040,-639360,161280],[-65,2522,-36000,243552,-813360,1239840,-685440,80640],[18,-798,13392,-110592,476640,-1032480,967680,-241920],[-2,100,-1944,19200,-103200,296640,-403200,161280]]

def diagonalData : Fin 6→ZP := ![
  [-1,4],
  [-1,6],
  [-1,12],
  [-1,0,0,210],
  [1,-8,8],
  [1,-12,24]]

def openingData : Fin 6→List ZP := ![
  [[-384],[1056],[-448],[-501],[165],[-34]],
  [[-9],[30],[-26],[2]],
  [[-10368],[40608],[-52368],[25535],[-5379],[454]],
  [[-156,-9240,60480],[3888,37080,-357840],[-15483,-42270,798120],[23549,-9480,-775320],[-14224,37746,278040],[2810,-13572,-18600]],
  [[228,-1560],[720,-4908],[-1516,10348],[-3653,24942],[2080,-14204],[5162,-35248]],
  [[144,-1440],[-216,2304],[-472,4200],[468,-4344],[291,-2768],[138,-1304]]]

def quotientData : Fin 6→List ZP := ![
  [[768,-13824,55296],[-4224,78336,-451584,552960],[8672,-183552,1414656,-3379200,1843200],[-8128,224640,-2173440,7956480,-9584640,2580480],[3659,-146772,1716912,-8719680,17176320,-10644480,1290240],[-987,47124,-668592,4403520,-12890880,14515200,-3870720],[94,-6024,100320,-827520,3294720,-5806080,2580480]],
  [[2916,-46656,139968],[-14580,274104,-1259712,1399680],[28935,-655020,4228848,-8942400,4665600],[-29229,801000,-6858000,22070880,-24805440,6531840],[15877,-517584,5642496,-25328160,45677520,-27216000,3265920],[-4404,167490,-2249316,13377960,-35555760,37558080,-9797760],[488,-21372,344160,-2600640,9473760,-15240960,6531840]],
  [[186624,-1866240,4478976],[-943488,11819520,-44043264,44789760],[1891296,-30336768,158132736,-298598400,149299200],[-1918608,39464640,-272920320,770964480,-811192320,209018880],[1036415,-26785164,238450032,-926320320,1533530880,-879621120,104509440],[-285315,8986716,-100431792,514745280,-1235761920,1227985920,-313528320],[31558,-1176504,16115040,-105217920,342351360,-505128960,209018880]],
  [[576],[-6144,5760],[23536,-40000,19200],[-43232,107840,-106560,26880],[40048,-135496,206640,-114240,13440],[-17664,79248,-172080,161280,-40320],[2880,-17072,49440,-67200,26880]],
  [[432,864],[1332,-576,8640],[-3990,504,-31200,28800],[-5550,-12900,37200,-119520,40320],[7683,13158,-28200,156240,-151200,20160],[8280,8352,27360,-69120,181440,-60480],[-5166,-5880,-9600,8640,-60480,40320]],
  [[0,1728],[360,-9792,17280],[-1684,22608,-91200,57600],[2380,-28200,180480,-279360,80640],[-957,20356,-164760,456960,-322560,40320],[63,-7356,70920,-299520,423360,-120960],[-162,560,-12720,64320,-161280,80640]]]

def openingPowers0 : Fin 6→ℕ := ![1,2,1,0,0,0]
def openingPowers1 : Fin 6→ℕ := ![0,0,0,1,0,1]
def openingPowers2 : Fin 6→ℕ := ![0,1,0,0,1,0]
def scaleData : Fin 6→ℤ := ![64,243,15552,35,2,12]

def tensorRead {R : Type*} [CommRing R] (g u : R) (p : List ZP) : R :=
  horner u (p.map (fun c=>IntegerPolyRootReplay.eval c g))

def carrier {R : Type*} [CommRing R] (g u : R) : R := tensorRead g u carrierData
def opening {R : Type*} [CommRing R] (i : Fin 6) (g u : R) : R := tensorRead g u (openingData i)
def diagonalRoot {R : Type*} [CommRing R] (i : Fin 6) (g : R) : R := IntegerPolyRootReplay.eval (diagonalData i) g
def boundary {R : Type*} [CommRing R] (i : Fin 6) (u : R) : R :=
  u^(openingPowers0 i)*(u-1)^(openingPowers1 i)*(u-2)^(openingPowers2 i)

def tensorCircuit (p : List ZP) : Circuit := nestedC .y (p.map Circuit.atom)
def boundaryCircuit (i : Fin 6) : Circuit :=
  powC .y (openingPowers0 i) ⊠ powC (.sub .y (intC 1)) (openingPowers1 i) ⊠
    powC (.sub .y (intC 2)) (openingPowers2 i)

def satLeft (i : Fin 6) : Circuit := intC (scaleData i) ⊠ tensorCircuit carrierData
def satRight (i : Fin 6) : Circuit :=
  boundaryCircuit i ⊠ tensorCircuit (openingData i) ⊞ (.atom (diagonalData i)) ⊠ tensorCircuit (quotientData i)

/-- Both sides have diagonal degree at most seven. The signed coefficient
bound and exact packed equality are checked over the integers. -/
theorem saturation_check (i : Fin 6) : check 8 (2^64) (satLeft i) (satRight i)=true := by
  fin_cases i <;> decide

theorem tensorCircuit_read {R : Type*} [CommRing R] (g u : R) (p : List ZP) :
    Kronecker.value g u (tensorCircuit p)=tensorRead g u p := by
  simp only [tensorCircuit,tensorRead,nestedC_value,List.map_map,Function.comp_def,Kronecker.value]

theorem boundaryCircuit_read {R : Type*} [CommRing R] (g u : R) (i : Fin 6) :
    Kronecker.value g u (boundaryCircuit i)=boundary i u := by
  simp only [boundaryCircuit,boundary,Kronecker.value,powC_value,intC_value,Int.cast_one,Int.cast_ofNat]

theorem saturation_identity {R : Type*} [CommRing R] [Nontrivial R] (i : Fin 6) (g u : R) :
    (scaleData i:R)*carrier g u=
      boundary i u*opening i g u+diagonalRoot i g*tensorRead g u (quotientData i) := by
  simpa only [satLeft,satRight,Kronecker.value,intC_value,tensorCircuit_read,boundaryCircuit_read,
    carrier,opening,diagonalRoot] using of_check g u (saturation_check i)

/-- The finite-candidate proof pays the diagonal factor. This local
cancellation assumes it explicitly. -/
theorem saturated_root {K : Type*} [Field K] (i : Fin 6) (g u : K)
    (diagonal : diagonalRoot i g=0) (D0 : carrier g u=0)
    (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) : opening i g u=0 := by
  have e := saturation_identity i g u
  rw [D0,diagonal,mul_zero,zero_mul,add_zero] at e
  have live : boundary i u≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ u1)) (pow_ne_zero _ u2)
  exact (mul_eq_zero.mp e.symm).resolve_left live

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
