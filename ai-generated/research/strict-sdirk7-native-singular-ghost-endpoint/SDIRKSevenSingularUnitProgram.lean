module
public import SDIRKSevenSingularSquareTape
public import SDIRKSevenSingularSpectralZData
public import SDIRKSevenSingularSpectralAData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

def singularDegree30Data (front : Bool) : List (List Int) :=
  if front then singularProjA.degree30 else singularProjZ.degree30

def singularGapRawData (front : Bool) : SingularGapCertificate :=
  if front then singularGapA else singularGapZ

def singularScaleInt (front : Bool) : Int := if front then 88 else 11
def singularPrime (front : Bool) : Nat := if front then 31 else 23
def singularDegree30Low (front : Bool) : List (List Int) := (singularDegree30Data front).take 30

theorem singularDegree30Low_length (front : Bool) : (singularDegree30Low front).length=30 := by
  cases front <;> rfl

theorem singularDegree30Data_split (front : Bool) :
    singularDegree30Data front=singularDegree30Low front++[[singularScaleInt front,0]] := by
  cases front <;> rfl

abbrev SingularUVec := TowerVector.Vec Nat 1
abbrev SingularZVec := TowerVector.Vec SingularUVec 29
def singularUVecVal (q : List Nat) : SingularUVec := ⟨q.take 2,List.length_take_le _ _⟩
def singularUVZero (q : SingularUVec) : Bool := q.val.all (·==0)
def singularURel : SingularUVec := ⟨[1,2],by decide⟩

@[implicit_reducible] def singularUOps (p : Nat) : Arithmetic SingularUVec :=
  letI : Arithmetic Nat := residueOps p
  gOps (·==0) singularURel

def singularUVal (p : Nat) : SingularUVec :=
  letI : Arithmetic Nat := residueOps p
  gRoot 0

def singularYRel (front : Bool) : SingularZVec :=
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  ⟨scaledSide (singularScaleInt front:SingularUVec)
    ((singularDegree30Low front).map (fun a=>horner (singularUVal (singularPrime front)) (a.take 2))),
    by rw [scaledSide_length,List.length_map,singularDegree30Low_length]; decide⟩

@[implicit_reducible] def singularZOps (front : Bool) : Arithmetic SingularZVec :=
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  gOps singularUVZero (singularYRel front)

def singularYVal (front : Bool) : SingularZVec :=
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  gRoot 28

def singularZVecVal (l : List (List Nat)) : SingularZVec :=
  ⟨(l.take 30).map singularUVecVal,by rw [List.length_map]; exact List.length_take_le _ _⟩

def singularZIsOne (front : Bool) (q : SingularZVec) : Bool :=
  letI : Arithmetic Nat := residueOps (singularPrime front)
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  letI : Arithmetic SingularZVec := singularZOps front
  (fill q).map fill==(fill (numR 1:SingularZVec)).map fill

structure SingularUnitCertificate where
  leadInv : Nat
  gapInv : List (List Nat)
  guardInv : List (List Nat)
  squareInv : List (List Nat)

def singularUnitInputs (front : Bool) (d : SingularUnitCertificate) :
    SingularZVec×SingularZVec×SingularZVec×SingularZVec×SingularZVec :=
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  letI : Arithmetic SingularZVec := singularZOps front
  let z := singularYVal front*numR d.leadInv
  let u : SingularZVec := gConst (singularUVal (singularPrime front))
  let r := singularGapRawData front
  let b := singularHorner z u r.lead
  let a := singularHorner z u r.const
  let v := -a*singularZVecVal d.gapInv
  (z,u,v,b,(singularScaleInt front:SingularZVec))

def singularUnitPassed (front : Bool) (d : SingularUnitCertificate) : Bool :=
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  letI : Arithmetic SingularZVec := singularZOps front
  let (z,u,v,b,l) := singularUnitInputs front d
  singularZIsOne front (l*numR d.leadInv) &&
  singularZIsOne front (b*singularZVecVal d.gapInv) &&
  singularZIsOne front (singularGuardTape front z u v*singularZVecVal d.guardInv) &&
  singularZIsOne front (singularGateTape front z u v*singularZVecVal d.squareInv)

end RKResearch.Certified.MixedResidue.AAFour
end
