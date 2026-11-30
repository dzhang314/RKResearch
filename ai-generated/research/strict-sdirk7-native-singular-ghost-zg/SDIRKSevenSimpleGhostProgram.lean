module
public import SDIRKSevenVisibleGhostExactProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

section Models
variable {A : Type u} [Arithmetic A]

def simpleZBank (i : Fin 3) : A :=
  if i=0 then numR 2 else if i=1 then -(numR 4:A) else numR 1

def simpleGBank (v : A) (i : Fin 3) : A :=
  if i=0 then numR 2*(numR 1+v)
  else if i=1 then -(numR 2*(numR 2+v)) else numR 2

def simpleGhostPairDifference (front rear : Bool) (z u v c d : A) (n : Int) : A :=
  let h := if front then ghostBank false u else simpleZBank
  let k := if rear then simpleGBank v else simpleZBank
  c*ghostPairTapeQ z h k+d*ghostPairTapeP z h k ⊖ (n:A)

end Models

local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith

abbrev SimpleW := TowerVector.Vec GhostV 2

def simpleWRel (rear : Bool) : SimpleW :=
  if rear then ⟨[((-2:Int):GhostV),numR 1,numR 4],by decide⟩ else gEmpty 2

@[implicit_reducible] def simpleWArith (rear : Bool) : Arithmetic SimpleW := gOps ghostVZero (simpleWRel rear)

def simpleWRoot : SimpleW := gRoot 1

def simpleGhostDifference (front rear : Bool) (t : VisibleGhostExact) : List SimpleW :=
  letI : Arithmetic SimpleW := simpleWArith rear
  letI : Arithmetic (List SimpleW) := listArith SimpleW
  let z : List SimpleW := [numR 0,numR 1]
  let u : List SimpleW := [gConst ghostVRoot]
  let v : List SimpleW := [simpleWRoot]
  simpleGhostPairDifference front rear z u v (t.qWeight.map ghostULoad) (t.pWeight.map ghostULoad) t.norm

def simpleGhostPassed (front rear : Bool) (t : VisibleGhostExact) : Bool :=
  (simpleGhostDifference front rear t).all ghostUZero

end RKResearch.Certified.MixedResidue.AAFour
end
