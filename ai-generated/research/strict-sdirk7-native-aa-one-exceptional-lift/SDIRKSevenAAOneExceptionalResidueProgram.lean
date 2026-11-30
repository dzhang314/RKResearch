module
public import SDIRKSevenAAOneExceptionalData
public import SDIRKSevenNormalizedVector

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

@[implicit_reducible] def mod11ExceptionScalar : Arithmetic Nat := residueOps 11
local instance : Arithmetic Nat := mod11ExceptionScalar

def exceptionFInt (two : Bool) (i : Fin (exceptionVDim two+2)) : Int :=
  (((exceptionExact two).f)[i.val]?).getD 0

def exceptionFNat (two : Bool) (i : Fin (exceptionVDim two+2)) : Nat :=
  fromInt 11 (exceptionFInt two i)

def exceptionFInvN (two : Bool) : Nat := (exceptionRows two).fInv

abbrev ExcVV (two : Bool) := TowerVector.Vec Nat (exceptionVDim two)

@[implicit_reducible]
def exceptionVArith (two : Bool) : Arithmetic (ExcVV two) :=
  gOps (·==0) (normalizedVec (exceptionFNat two) (exceptionFInvN two))

def exceptionVVec (two : Bool) (xs : List Nat) : ExcVV two :=
  ⟨xs.take (exceptionVDim two+1),List.length_take_le _ _⟩

def exceptionVRootV (two : Bool) : ExcVV two :=
  ⟨[numR 0,numR 1],by cases two <;> decide⟩

def exceptionVZero (two : Bool) (p : ExcVV two) : Bool := p.val.all (·==0)

def exceptionQInvV (two : Bool) : ExcVV two :=
  exceptionVVec two (exceptionRows two).qInv

def exceptionQColV (two : Bool) (i : Fin 5) : ExcVV two :=
  letI : Arithmetic (ExcVV two) := exceptionVArith two
  horner (exceptionVRootV two) (excCol (exceptionExact two).q i.val)

abbrev ExcZV (two : Bool) := TowerVector.Vec (ExcVV two) 3

@[implicit_reducible]
def exceptionZArith (two : Bool) : Arithmetic (ExcZV two) :=
  letI : Arithmetic (ExcVV two) := exceptionVArith two
  gOps (exceptionVZero two) (normalizedVec (exceptionQColV two) (exceptionQInvV two))

def exceptionZRootV (two : Bool) : ExcZV two :=
  letI : Arithmetic (ExcVV two) := exceptionVArith two
  gRoot 2

def exceptionVPromoted (two : Bool) : ExcZV two := gConst (exceptionVRootV two)

def exceptionZVec (two : Bool) (xs : List (List Nat)) : ExcZV two :=
  ⟨(xs.take 4).map (exceptionVVec two),by rw [List.length_map]; exact List.length_take_le _ _⟩

def exceptionZPad (two : Bool) (a : ExcZV two) : List (List Nat) :=
  letI : Arithmetic (ExcVV two) := exceptionVArith two
  (fill a).map fill

def exceptionDVal (two : Bool) : ExcZV two :=
  letI : Arithmetic (ExcZV two) := exceptionZArith two
  bihorner (exceptionVPromoted two) (exceptionZRootV two) (exceptionExact two).d

def exceptionNVal (two rear : Bool) : ExcZV two :=
  letI : Arithmetic (ExcZV two) := exceptionZArith two
  let a : ExcZV two := numR (exceptionExact two).tag
  let v := exceptionVPromoted two
  let z := exceptionZRootV two
  if rear then exceptionTapeRankShared z v a else exceptionTapeRankShared z a v

def exceptionDInvV (two rear : Bool) : ExcZV two :=
  exceptionZVec two (if rear then (exceptionRows two).dR else (exceptionRows two).dF)

def exceptionNInvV (two rear : Bool) : ExcZV two :=
  exceptionZVec two (if rear then (exceptionRows two).nR else (exceptionRows two).nF)

def exceptionQLeadPassed (two : Bool) : Bool :=
  letI : Arithmetic (ExcVV two) := exceptionVArith two
  fill (exceptionQInvV two*exceptionQColV two (Fin.last 4))==fill ((numR 1):ExcVV two)

def exceptionUnitPassed (two rear : Bool) : Bool :=
  letI : Arithmetic (ExcZV two) := exceptionZArith two
  exceptionZPad two (exceptionDVal two * exceptionDInvV two rear+
     exceptionNVal two rear * exceptionNInvV two rear)==exceptionZPad two ((numR 1):ExcZV two)

def exceptionResiduePassed (two : Bool) : Bool :=
  exceptionQLeadPassed two && (exceptionUnitPassed two false && exceptionUnitPassed two true)

end RKResearch.Certified.MixedResidue.AAFour
end
