module
public import SDIRKSevenAALeaderData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (Vec gOps gRoot gConst residueOps fill)

/-- Right side of the monic Q leader, not the negative of its whole
polynomial. The degree-six coordinate has an integral monic relation. -/
def leaderZLow : List Int := [-5040,15120,-12600,4200,-630,42]

def leaderFHead : List (List Int) := primaryFCoeffs.take 9

def leaderFLead : List Int := primaryFCoeffs.getLastD []

def scaledSide {R : Type u} [Arithmetic R] (l : R) : List R→List R
  | []=>[]
  | x::xs=>(-(x*(l ⇈ xs.length)))::scaledSide l xs

theorem scaledSide_length {R : Type u} [Arithmetic R] (l : R) (xs : List R) :
    (scaledSide l xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scaledSide,ih]

abbrev LBase := TowerVector.Vec Nat 5
abbrev LTop := TowerVector.Vec LBase 8

@[implicit_reducible] def leaderScalar : Arithmetic Nat := residueOps 13

local instance : Arithmetic Nat := leaderScalar

def zRelV : LBase := ⟨leaderZLow.map (fromInt 13),by decide⟩

@[implicit_reducible] def leaderBaseOps : Arithmetic LBase := gOps (·==0) zRelV
local instance : Arithmetic LBase := leaderBaseOps

def leaderZV : LBase := gRoot 4

def leaderLV : LBase := horner leaderZV leaderFLead

def yRelV : LTop := ⟨scaledSide leaderLV (leaderFHead.map (horner leaderZV)),by
  rw [scaledSide_length,List.length_map]; decide⟩

def baseZero (a : LBase) : Bool := a.val.all (·==0)

@[implicit_reducible] def leaderTopOps : Arithmetic LTop := gOps baseZero yRelV
local instance : Arithmetic LTop := leaderTopOps

def leaderYV : LTop := gRoot 7

def lbConst (a : List Nat) : LBase := ⟨a.take 6,by rw [List.length_take]; omega⟩

def ltConst (a : List (List Nat)) : LTop :=
  ⟨(a.take 9).map lbConst,by rw [List.length_map,List.length_take]; omega⟩

def leaderLiV : LBase := lbConst leaderBaseInv

def leaderMiV : LTop := ltConst leaderMinorInv

def leaderNiV : LTop := ltConst leaderNormInv

def leaderZTopV : LTop := gConst leaderZV

def leaderSV : LTop := leaderYV*gConst leaderLiV

def wMinorNumerator {R : Type u} [Arithmetic R] (s z : R) : R×R :=
  let a:=qValues s z
  let b:=bareValues s z
  (wDen a b,wNum a b)

def leaderMnV : LTop×LTop := wMinorNumerator leaderSV leaderZTopV

def leaderWV : LTop := leaderMnV.2*leaderMiV

def leaderNormV : LTop := pNorm leaderSV leaderZTopV leaderWV

def topFill (a : LTop) : List (List Nat) := (fill a).map fill

def leaderBaseCheck : Bool := fill (leaderLV*leaderLiV)==fill (numR 1 : LBase)

def leaderMinorCheck : Bool := topFill (leaderMnV.1*leaderMiV)==topFill (numR 1 : LTop)

def leaderNormCheck : Bool := topFill (leaderNormV*leaderNiV)==topFill (numR 1 : LTop)

def leaderAllPassed : Bool := leaderBaseCheck && leaderMinorCheck && leaderNormCheck

end RKResearch.Certified.MixedResidue.AAFour
end
