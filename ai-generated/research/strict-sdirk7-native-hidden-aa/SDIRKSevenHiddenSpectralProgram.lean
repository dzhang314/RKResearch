module
public import SDIRKSevenHiddenSimpleProgram
public import SDIRKSevenSparseDetProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

section Tape
variable {A : Type u} [Arithmetic A]

/-- Causal two-clock cut with literal (scaled) fourth clock beta. -/
def hiddenC2Tape (z a b : A) (h k : Fin 3→A) : A :=
  let t := ghostBeta z h (ghostAdvance k) 0
  let m := ghostBeta z (ghostAdvance h) k 1
  let s (j : Nat) := ghostBeta z h k j
  hiddenALeader a*z*(t*s 2 ⊖ m*s 1) ⊖ b*(t*s 1 ⊖ m*s 0)
end Tape

local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic HiddenAlpha := hiddenAlphaArith
local instance : Arithmetic HiddenBeta := hiddenBetaArith
local instance (A : Type u) [Arithmetic A] : Arithmetic (List A) := listArith A

abbrev HiddenZ := List HiddenBeta
abbrev HiddenV := List HiddenZ

def hiddenATapes : HiddenV×HiddenV×HiddenV :=
  let z : HiddenV := [[numR 0,numR 1]]
  let v : HiddenV := [[],[numR 1]]
  let a : HiddenV := [[gConst hiddenAlphaRoot]]
  let b : HiddenV := [[hiddenBetaRoot]]
  let H := ghostBank true a
  let K := ghostBank false v
  (ghostPairTapeQ z H K,hiddenSimpleC1 z a b H K,hiddenC2Tape z a b H K)

def hiddenZZero (p : HiddenZ) : Bool := p.all hiddenBetaZero

def hiddenVAt (p : HiddenV) (i : Nat) : HiddenZ := p[i]?.getD []

def hiddenTapeProjection (second : Bool) : HiddenZ :=
  let p := hiddenATapes
  let Q : Fin (3+1)→HiddenZ := fun i=>hiddenVAt p.1 i.val
  if second then
    tapeResultant hiddenZZero Q (fun i : Fin (6+1)=>hiddenVAt p.2.2 i.val)
  else
    tapeResultant hiddenZZero Q (fun i : Fin (3+1)=>hiddenVAt p.2.1 i.val)

def hiddenBasis (i : Fin 6) : HiddenBeta :=
  ((gConst hiddenAlphaRoot : HiddenBeta)⇈(i.val%3))*hiddenBetaRoot⇈(i.val/3)

def hiddenBasisAt (a : HiddenBeta) (i : Fin 6) : Int :=
  let b := a.val[i.val/3]?.getD (numR 0)
  b.val[i.val%3]?.getD 0

def hiddenNormRaw (second : Bool) : List Int :=
  let f := hiddenTapeProjection second
  sparseTapeDet (fun x : List Int=>x.all (·==0)) 6 (fun i j=>
    (f*[hiddenBasis i]).map (fun c=>hiddenBasisAt c j))

def hiddenNormShift (second : Bool) : Nat := if second then 78 else 48
def hiddenNormDegree (second : Bool) : Nat := if second then 252 else 126

def hiddenNormBody (second : Bool) (xs : List Int) : List Int :=
  (xs.drop (hiddenNormShift second)).take (hiddenNormDegree second+1)

def hiddenNormEdges (second : Bool) (xs : List Int) : Bool :=
  (xs.take (hiddenNormShift second)).all (·==0) &&
  (xs.drop (hiddenNormShift second+hiddenNormDegree second+1)).all (·==0) &&
  xs[hiddenNormShift second+hiddenNormDegree second]?.getD 0%101 != 0

structure HiddenASpectralWitness where
  bezF : List Int
  bezG : List Int

def hiddenSpectralVLengths : Bool :=
  hiddenATapes.1.length≤4 && hiddenATapes.2.1.length≤4 && hiddenATapes.2.2.length≤7

-- Keep this operation abstract, since Lean.Omega.IntList also has
-- a concrete list multiplication that is not polynomial convolution.
def hiddenBezoutDifference {A : Type u} [Arithmetic A] (p q a b : A) : A :=
  p*a+q*b ⊖ numR 1

def hiddenNormDifference (p q : List Int) (w : HiddenASpectralWitness) : List Int :=
  hiddenBezoutDifference p q w.bezF w.bezG

def hiddenASpectralPassed (w : HiddenASpectralWitness) : Bool :=
  let p := hiddenNormRaw false
  let q := hiddenNormRaw true
  hiddenSpectralVLengths && hiddenNormEdges false p && hiddenNormEdges true q &&
  (hiddenNormDifference (hiddenNormBody false p |>.map (·%101))
      (hiddenNormBody true q |>.map (·%101)) w).all (fun x=>x%101==0)

end RKResearch.Certified.MixedResidue.AAFour
end
