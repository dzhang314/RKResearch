module

public import RKCert.ReviewedNative.SDIRK8NineCubicRestriction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D3
open DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing QuadraticPackedRead

def u : Seq
  | 0=>[128483880,-1691511360,1317731520]
  | _=>[]

def v : Seq
  | 0=>[41149,-579080,453080]
  | _=>[]

def w : Seq
  | 0=>[-102735360,-521579520,227219005440,-3052999864320,6305843712000,-14322257510400]
  | 1=>[162444800,837688320,-570602726400,8997004369920,-29950940006400,51947423539200,-71611287552000]
  | 2=>[-1756160,-31610880,460043673600,-9521797662720,51498443673600,-88841746022400,145042097356800,-71611287552000]
  | 3=>[0,0,-115121556480,2897052856320,-20749276262400,45847155916800,-57540020428800,143222575104000]
  | _=>[]

def numP : ZP := [-117,1512,-1176]
def numS : ZP := [185,-2376,1848]
def law : Law:=⟨2,numS,numP,by decide⟩
def yr : Form:=atom 0 [] [1]
def target : Seq
  | 0=>numP
  | 1=>numS
  | 2=>[-2]
  | _=>[]

set_option maxRecDepth 4096 in
theorem original_rows (i : Fin 12) :
    equalCheck 2305843009213693952 (wordRow m2 u pencilL2 v i) (rowMod pencilThree2 w target 878080 i)=true := by
  fin_cases i <;> decide

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D3
