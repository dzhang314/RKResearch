module
public import SDIRKSevenAAPrimaryCoeffProgram
public import SDIRKSevenTowerVector

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

section Tape
variable {A : Type u} [Arithmetic A]

def ghostFact : Nat→Nat
  | 0 => 1
  | n+1 => (n+1)*ghostFact n

def ghostBetaWeight (i j k : Nat) : Nat :=
  (5040*ghostFact (i+k)*ghostFact j)/ghostFact (i+j+k+1)

def ghostSum (xs : List A) : A := xs.foldr (fun a b=>a+b) (numR 0)

def ghostBeta {m n : Nat} (z : A) (h : Fin m→A) (g : Fin n→A) (k : Nat) : A :=
  ghostSum (List.ofFn (fun i=>ghostSum (List.ofFn (fun j=>
    h i*g j*(z⇈(i.val+j.val))*numR (ghostBetaWeight i.val j.val k)))))

/-- Integer-scaled front arithmetic bank. `scaled` uses a=4u and
128 times the physical profile. The ordinary false branch uses 2H(u). -/
def ghostBank (scaled : Bool) (u : A) (i : Fin 3) : A :=
  let s : A := if scaled then numR 4 else numR 1
  if i=0 then numR 2*u⇈2*(u ⊖ s)
  else if i=1 then -(numR 2*u*(u ⊖ numR 2*s)*(numR 2*u ⊖ s))
  else (u ⊖ numR 2*s)*(u ⊖ s)⇈2

def ghostAdvance (h : Fin 3→A) (i : Fin 4) : A :=
  if i=0 then -(numR 6*h 0)
  else if i=1 then numR 6*(h 0 ⊖ h 1)
  else if i=2 then numR 3*h 1 ⊖ numR 6*h 2 else numR 2*h 2

def ghostPairTapeQ (z : A) (h k : Fin 3→A) : A :=
  ghostBeta z (ghostAdvance h) (ghostAdvance k) 0

def ghostPairTapeP (z : A) (h k : Fin 3→A) : A :=
  let t := ghostBeta z h (ghostAdvance k) 0
  let l := ghostBeta z h (ghostAdvance k) 1
  let m := ghostBeta z (ghostAdvance h) k 1
  ghostBeta z h k 2*t⇈2 ⊖ (l+m)*ghostBeta z h k 1*t+l*m*ghostBeta z h k 0

def ghostTapeQ (scaled : Bool) (z u v : A) : A :=
  ghostPairTapeQ z (ghostBank scaled u) (ghostBank false v)

def ghostTapeP (scaled : Bool) (z u v : A) : A :=
  ghostPairTapeP z (ghostBank scaled u) (ghostBank false v)

def ghostHorizon (k : Nat) (u : A) : A := numR 2 + numR k*u

def ghostCombination (scaled : Bool) (z u v c d : A) (n : Int) : A :=
  c*ghostTapeQ scaled z u v+d*ghostTapeP scaled z u v ⊖ (n:A)

end Tape

local instance : Arithmetic Int := coeffIntArith

abbrev GhostV := TowerVector.Vec Int 1

def ghostVRel : GhostV := ⟨[1,2],by decide⟩

@[implicit_reducible] def ghostVArith : Arithmetic GhostV := gOps (·==0) ghostVRel
local instance : Arithmetic GhostV := ghostVArith

def ghostVRoot : GhostV := gRoot 0

def ghostVZero (x : GhostV) : Bool := x.val.all (·==0)

def ghostVLoad (x : List Int) : GhostV := ⟨x.take 2,List.length_take_le _ _⟩

/-- Cubic power relation for a=4u; entirely integer over the same
quadratic v algebra, so no finite-field or rational evaluation drives this leaf. -/
abbrev GhostU := TowerVector.Vec GhostV 2

def ghostURel : GhostU := ⟨[(-(32:Int):GhostV),(-(12:Int):GhostV),((12:Int):GhostV)],by decide⟩

@[implicit_reducible] def ghostUArith : Arithmetic GhostU := gOps ghostVZero ghostURel
local instance : Arithmetic GhostU := ghostUArith

def ghostURoot : GhostU := gRoot 1

def ghostUZero (x : GhostU) : Bool := x.val.all ghostVZero

def ghostULoad (x : List (List Int)) : GhostU :=
  ⟨(x.take 3).map ghostVLoad,by rw [List.length_map]; exact List.length_take_le _ _⟩

structure VisibleGhostExact where
  norm : Int
  qWeight : List (List (List Int))
  pWeight : List (List (List Int))

def ghostLiveDifference (k : Nat) (t : VisibleGhostExact) : List GhostV :=
  letI : Arithmetic (List GhostV) := listArith GhostV
  let u : List GhostV := [numR 0,numR 1]
  let v : List GhostV := [ghostVRoot]
  let z := ghostHorizon k u
  let c := t.qWeight.map (fun row=>ghostVLoad (row.headD []))
  let d := t.pWeight.map (fun row=>ghostVLoad (row.headD []))
  ghostCombination false z u v c d t.norm

def ghostPureDifference (t : VisibleGhostExact) : List GhostU :=
  letI : Arithmetic (List GhostU) := listArith GhostU
  let z : List GhostU := [numR 0,numR 1]
  let u : List GhostU := [ghostURoot]
  let v : List GhostU := [gConst ghostVRoot]
  ghostCombination true z u v (t.qWeight.map ghostULoad) (t.pWeight.map ghostULoad) t.norm

def ghostLivePassed (k : Nat) (t : VisibleGhostExact) : Bool :=
  (ghostLiveDifference k t).all ghostVZero

def ghostPurePassed (t : VisibleGhostExact) : Bool :=
  (ghostPureDifference t).all ghostUZero

end RKResearch.Certified.MixedResidue.AAFour
end
