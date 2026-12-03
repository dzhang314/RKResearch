module

public import RKCert.ReviewedNative.SDIRK8NineCubicRestriction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D3
open DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing QuadraticPackedRead

def u : Seq
  | 0=>[914337984,-14046614400,17095417920]
  | _=>[]

def v : Seq
  | 0=>[19325019,-301353150,367278345]
  | _=>[]

def w : Seq
  | 0=>[-54362112,58194898944,-901047017472,2307818225664,647741251584,-31591814123520]
  | 1=>[85049344,-145784518656,2660402282496,-10846297190400,6717004922880,76547619993600,-189550884741120]
  | 2=>[-524288,117024251904,-2822201346048,18532258375680,-31081158420480,-36496246671360,339407418470400,-221142698864640]
  | 3=>[0,-29258815488,859115077632,-7454371749888,19555812605952,-1357922119680,-110162182717440,442285397729280]
  | _=>[]

def numP : ZP := [-3318,49980,-60690]
def numS : ZP := [5191,-77910,94605]
def law : Law:=⟨32,numS,numP,by decide⟩
def yr : Form:=atom 0 [] [1]
def target : Seq
  | 0=>numP
  | 1=>numS
  | 2=>[-32]
  | _=>[]

set_option maxRecDepth 4096 in
theorem original_rows (i : Fin 12) :
    equalCheck 4611686018427387904 (wordRow m1 u pencilL1 v i) (rowMod pencilThree1 w target 16384 i)=true := by
  fin_cases i <;> decide

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D3
