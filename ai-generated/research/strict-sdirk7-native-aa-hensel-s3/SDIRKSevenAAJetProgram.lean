module
public import SDIRKSevenTowerVector
public import SDIRKSevenAAHensel3Data
public import SDIRKSevenAAPrimaryCoeffData
public import SDIRKSevenAASecondaryHData
public import Init.Data.Rat

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (gEmpty gRoot gOps)

/-- Horner read of the nominal reciprocal of the coefficient tape.
The exported widths do not follow the specialized degree. -/
def reciprocalHorner {R : Type u} [Arithmetic R] (a : Nat→R) (x : R) : Nat→R
  | 0 => a 0
  | n+1 => a (n+1)+x*reciprocalHorner a x n

def jetColumn (rows : List (List Int)) (j : Nat) : List Int :=
  rows.map (fun r=>(r[j]?).getD 0)

def reciprocalTape {R : Type u} [Arithmetic R] (rows : List (List Int)) (n : Nat) (s x : R) : R :=
  reciprocalHorner (fun j=>horner s (jetColumn rows j)) x n

/-- Exact rational arithmetic, with no inverse instructions in this tape. -/
@[implicit_reducible] def jetRatArith : Arithmetic Rat where
  toIntCast := inferInstance
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  inv := fun _=>0

local instance : Arithmetic Rat := jetRatArith

abbrev JetVec (d : Nat) := TowerVector.Vec Rat d

def jetRel (d : Nat) : JetVec d := gEmpty d

@[implicit_reducible] def jetOps (d : Nat) : Arithmetic (JetVec d) := gOps (·==0) (jetRel d)

local instance (d : Nat) : Arithmetic (JetVec d) := jetOps d

def jetOfRat (d : Nat) (a : List Rat) : JetVec d := ⟨a.take (d+1),by rw [List.length_take]; omega⟩

def jetT (d : Nat) : JetVec (d+1) := gRoot d

def jetShift (a : Int) (d : Nat) : JetVec (d+1) := (a:JetVec (d+1))+jetT d

def jetZero {d : Nat} (a : JetVec d) : Bool := a.val.all (·==0)

def hensel3Root : JetVec 9 := jetOfRat 9 hensel3Coeffs

def hensel3Front : JetVec 9 := reciprocalTape primaryFCoeffs 30 (jetShift 3 8) hensel3Root

def hensel3Rear : JetVec 9 := reciprocalTape secondaryHCoeffs 92 (jetShift 3 8) hensel3Root

def hensel3Passed : Bool := jetZero hensel3Front && jetZero hensel3Rear

end RKResearch.Certified.MixedResidue.AAFour
end
