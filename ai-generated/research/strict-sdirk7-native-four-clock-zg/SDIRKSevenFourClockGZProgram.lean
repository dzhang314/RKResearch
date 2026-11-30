module
public import SDIRKSevenSimpleGhostProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

section Tape
variable {A : Type u} [Arithmetic A]

def fourTapeLeg3 (z x : A) : A :=
  numR 20*x⇈3 ⊖ numR 30*z*x⇈2+numR 12*z⇈2*x ⊖ z⇈3
def fourTapeLeg4 (z x : A) : A :=
  numR 70*x⇈4 ⊖ numR 140*z*x⇈3+numR 90*z⇈2*x⇈2 ⊖ numR 20*z⇈3*x+z⇈4

def fourClockDTape (z v : A) : A :=
  let y := z ⊖ numR 1
  let p := fourTapeLeg3 z y
  let q := fourTapeLeg4 z y
  let a := numR 70*p
  let b := (-(numR 280*y)+numR 140*z)*p+numR 20*q
  let c := (numR 420*y⇈2 ⊖ numR 420*z*y+numR 90*z⇈2)*p ⊖
    (numR 60*y ⊖ numR 30*z)*q
  let d := (-(numR 280*y⇈3)+numR 420*z*y⇈2 ⊖ numR 180*z⇈2*y+numR 20*z⇈3)*p+
    (numR 60*y⇈2 ⊖ numR 60*z*y+numR 12*z⇈2)*q
  a*v⇈3+b*v⇈2+c*v+d

def fourClockGZDiff (z v a b : A) (n : Int) : A :=
  a*fourClockDTape z v+b*ghostPairTapeQ z simpleZBank (simpleGBank v) ⊖ (n:A)

end Tape

local instance : Arithmetic Int := coeffIntArith

abbrev GhostCubic := TowerVector.Vec Int 2
def ghostCubicRelation : GhostCubic := ⟨[-2,1,4],by decide⟩
@[implicit_reducible] def ghostCubicArith : Arithmetic GhostCubic := gOps (·==0) ghostCubicRelation
local instance : Arithmetic GhostCubic := ghostCubicArith
def ghostCubicRoot : GhostCubic := gRoot 1
def ghostCubicZero (x : GhostCubic) : Bool := x.val.all (·==0)
def ghostCubicLoad (x : List Int) : GhostCubic := ⟨x.take 3,List.length_take_le _ _⟩

structure FourClockGZCertificate where
  norm : Int
  dWeight : List (List Int)
  qWeight : List (List Int)

def fourClockGZDifference (a : FourClockGZCertificate) : List GhostCubic :=
  letI : Arithmetic (List GhostCubic) := listArith GhostCubic
  let z : List GhostCubic := [numR 0,numR 1]
  let v : List GhostCubic := [ghostCubicRoot]
  fourClockGZDiff z v (a.dWeight.map ghostCubicLoad) (a.qWeight.map ghostCubicLoad) a.norm

def fourClockGZPass (a : FourClockGZCertificate) : Bool :=
  (fourClockGZDifference a).all ghostCubicZero

end RKResearch.Certified.MixedResidue.AAFour
end
