module
public import SDIRKSevenFourClockGZProgram
public import SDIRKSevenHiddenSimpleProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

variable {A : Type u} [Arithmetic A]

def fourClockPureAGDiff (z a v U V : A) (n : Int) : A :=
  U*fourClockDTape z v+
    V*ghostPairTapeQ z (ghostBank true a) (simpleGBank v) ⊖ (n:A)

local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic HiddenAlpha := hiddenAlphaArith

abbrev PureAG := TowerVector.Vec HiddenAlpha 2

def pureAGRel : PureAG := ⟨[((-2:Int):HiddenAlpha),numR 1,numR 4],by decide⟩
@[implicit_reducible] def pureAGArith : Arithmetic PureAG := gOps hiddenAlphaZero pureAGRel
local instance : Arithmetic PureAG := pureAGArith
def pureAGRoot : PureAG := gRoot 1
def pureAGZero (x : PureAG) : Bool := x.val.all hiddenAlphaZero
def pureAGLoad (x : List (List Int)) : PureAG :=
  ⟨(x.take 3).map hiddenAlphaLoad,by rw [List.length_map]; exact List.length_take_le _ _⟩

structure PureAGCertificate where
  norm : Int
  dWeight : List (List (List Int))
  qWeight : List (List (List Int))

def fourClockPureAGDifference (t : PureAGCertificate) : List PureAG :=
  letI : Arithmetic (List PureAG) := listArith PureAG
  let z : List PureAG := [numR 0,numR 1]
  let a : List PureAG := [gConst hiddenAlphaRoot]
  let v : List PureAG := [pureAGRoot]
  fourClockPureAGDiff z a v (t.dWeight.map pureAGLoad) (t.qWeight.map pureAGLoad) t.norm

def fourClockPureAGPass (t : PureAGCertificate) : Bool :=
  (fourClockPureAGDifference t).all pureAGZero

end RKResearch.Certified.MixedResidue.AAFour
end
