module
public import SDIRKSevenFourClockFinalGProgram
public import SDIRKSevenAALeaderProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

def rearZ9Low : List Int :=
  [-1568000,5880000,-9267300,8046325,-4241250,1408305,-295150,37815,-2706]

section Tape
variable {A : Type u} [Arithmetic A]
def rearZ9Pairs (y l u : A) : A×A :=
  let h := ghostBank false u
  let k : Fin 3→A := simpleZBank
  let f := ghostAdvance h
  let g := ghostAdvance k
  let t := fourGScaledBeta y l h g 0
  let h₁ := fourGScaledBeta y l h g 1
  let k₁ := fourGScaledBeta y l f k 1
  (fourGScaledBeta y l f g 0,
    fourGScaledBeta y l h k 2*t⇈2 ⊖
      (h₁+k₁)*fourGScaledBeta y l h k 1*t+h₁*k₁*fourGScaledBeta y l h k 0)
end Tape

local instance : Arithmetic Int := coeffIntArith
abbrev RZZ := TowerVector.Vec Int 8
def rearZ9Rel : RZZ := ⟨scaledSide 83 rearZ9Low,by rw [scaledSide_length]; decide⟩
@[implicit_reducible] def rearZ9Ops : Arithmetic RZZ := gOps (·==0) rearZ9Rel
local instance : Arithmetic RZZ := rearZ9Ops
def rearZ9Zero (x : RZZ) : Bool := x.val.all (·==0)
def rearZ9Root : RZZ := gRoot 7
def rearZ9Load (s : String) : RZZ := ⟨(singularDecodeColumn s).take 9,List.length_take_le _ _⟩
def rearZ9FrontA : List RZZ×List RZZ :=
  letI : Arithmetic (List RZZ) := listArith RZZ
  rearZ9Pairs [rearZ9Root] (numR 83) [numR 0,numR 1]
def rearZ9Const : RZZ := fourGPseudoConst rearZ9FrontA.1 rearZ9FrontA.2
def rearZ9TailPassed : Bool :=
  ((fourGPseudoA rearZ9FrontA.1 rearZ9FrontA.2).drop 3).all rearZ9Zero &&
  ((fourGPseudoB rearZ9FrontA.1 rearZ9FrontA.2).drop 2).all rearZ9Zero
def rearZ9UnitPassed (w : RZZ) (n : Int) : Bool :=
  rearZ9Zero (w*rearZ9Const ⊖ (n:RZZ))
end RKResearch.Certified.MixedResidue.AAFour
end
