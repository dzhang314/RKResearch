module
public import SDIRKSevenSimpleGhostProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

section Arithmetic
variable {A : Type u} [Arithmetic A]
def hiddenALeader (a : A) : A := a⇈2 ⊖ numR 8*a ⊖ numR 8
def hiddenC0 (a : A) : A := -(numR 6*a⇈2)+numR 42*a+numR 48
def hiddenD0 (a : A) : A := numR 3*a⇈2 ⊖ numR 18*a ⊖ numR 24

def hiddenSimpleC1 (z a b : A) (h k : Fin 3→A) : A :=
  hiddenALeader a*z*ghostBeta z h (ghostAdvance k) 1 ⊖ b*ghostBeta z h (ghostAdvance k) 0

def hiddenSimpleCombination (rear : Bool) (z a b v q c : A) (n : Int) : A :=
  let H := ghostBank true a
  let K := if rear then simpleGBank v else simpleZBank
  q*ghostPairTapeQ z H K+c*hiddenSimpleC1 z a b H K ⊖ (n:A)
end Arithmetic

local instance : Arithmetic Int := coeffIntArith

abbrev HiddenAlpha := TowerVector.Vec Int 2
def hiddenAlphaRel : HiddenAlpha := ⟨[-32,-12,12],by decide⟩
@[implicit_reducible] def hiddenAlphaArith : Arithmetic HiddenAlpha := gOps (·==0) hiddenAlphaRel
local instance : Arithmetic HiddenAlpha := hiddenAlphaArith
def hiddenAlphaRoot : HiddenAlpha := gRoot 1
def hiddenAlphaZero (a : HiddenAlpha) : Bool := a.val.all (·==0)

abbrev HiddenBeta := TowerVector.Vec HiddenAlpha 1
def hiddenBetaRel : HiddenBeta :=
  let a := hiddenAlphaRoot
  ⟨[-(hiddenALeader a*hiddenD0 a),-hiddenC0 a],by decide⟩
@[implicit_reducible] def hiddenBetaArith : Arithmetic HiddenBeta := gOps hiddenAlphaZero hiddenBetaRel
local instance : Arithmetic HiddenBeta := hiddenBetaArith
def hiddenBetaRoot : HiddenBeta := gRoot 0
def hiddenBetaZero (a : HiddenBeta) : Bool := a.val.all hiddenAlphaZero

abbrev HiddenOmega := TowerVector.Vec HiddenBeta 2
def hiddenOmegaRel (g : Bool) : HiddenOmega :=
  if g then ⟨[((-2:Int):HiddenBeta),numR 1,numR 4],by decide⟩ else gEmpty 2
@[implicit_reducible] def hiddenOmegaArith (g : Bool) : Arithmetic HiddenOmega :=
  gOps hiddenBetaZero (hiddenOmegaRel g)
def hiddenOmegaRoot : HiddenOmega := gRoot 1
def hiddenOmegaZero (a : HiddenOmega) : Bool := a.val.all hiddenBetaZero

def hiddenAlphaLoad (x : List Int) : HiddenAlpha := ⟨x.take 3,List.length_take_le _ _⟩
def hiddenBetaLoad (x : List (List Int)) : HiddenBeta :=
  ⟨(x.take 2).map hiddenAlphaLoad,by rw [List.length_map]; exact List.length_take_le _ _⟩
def hiddenOmegaLoad (x : List (List (List Int))) : HiddenOmega :=
  ⟨(x.take 3).map hiddenBetaLoad,by rw [List.length_map]; exact List.length_take_le _ _⟩

structure HiddenSimpleExact where
  norm : Int
  qWeight : List (List (List (List Int)))
  cWeight : List (List (List (List Int)))

def hiddenSimpleDifference (rear : Bool) (t : HiddenSimpleExact) : List HiddenOmega :=
  letI : Arithmetic HiddenOmega := hiddenOmegaArith rear
  letI : Arithmetic (List HiddenOmega) := listArith HiddenOmega
  let z : List HiddenOmega := [numR 0,numR 1]
  let a : List HiddenOmega := [gConst (gConst hiddenAlphaRoot)]
  let b : List HiddenOmega := [gConst hiddenBetaRoot]
  let v : List HiddenOmega := [hiddenOmegaRoot]
  hiddenSimpleCombination rear z a b v (t.qWeight.map hiddenOmegaLoad) (t.cWeight.map hiddenOmegaLoad) t.norm

def hiddenSimplePassed (rear : Bool) (t : HiddenSimpleExact) : Bool :=
  (hiddenSimpleDifference rear t).all hiddenOmegaZero

end RKResearch.Certified.MixedResidue.AAFour
end
