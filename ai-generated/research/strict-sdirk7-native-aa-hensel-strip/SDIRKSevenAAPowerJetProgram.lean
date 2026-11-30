module
public import SDIRKSevenAAJetProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (gOps gConst gRoot)

local instance (d : Nat) : Arithmetic (JetVec d) := jetOps d

/-- Precision d+2 and rank k+2. -/
abbrev PowerVec (d k : Nat) := TowerVector.Vec (JetVec (d+1)) (k+1)

def powerRel (d k : Nat) (v : List (List Rat)) : PowerVec d k :=
  ⟨(v.take (k+2)).map (jetOfRat (d+1)),by rw [List.length_map,List.length_take]; omega⟩

@[implicit_reducible] def powerOps {d k : Nat} (rel : PowerVec d k) : Arithmetic (PowerVec d k) :=
  gOps jetZero rel

def powerTape {d k : Nat} (rel : PowerVec d k) (rev : Bool) (tag : Int) (rows : List (List Int)) (n : Nat) : PowerVec d k :=
  letI : Arithmetic (PowerVec d k) := powerOps rel
  let s := jetShift tag d
  let z := gRoot k
  reciprocalHorner (fun j=>gConst (horner s (jetColumn rows (if rev then j else n-j)))) z n

def powerZero {d k : Nat} (a : PowerVec d k) : Bool := a.val.all jetZero

def powerMulH {d k : Nat} (rel a : PowerVec d k) (i j : Nat) : JetVec (d+1) :=
  letI : Arithmetic (PowerVec d k) := powerOps rel
  let c := (gRoot k ⇈ i)*a
  (c.val[j]?).getD (numR 0)

def powerNorm2 {R : Type u} [Arithmetic R] (f : Fin 2→Fin 2→R) : R :=
  f 0 0*f 1 1 ⊖ f 0 1*f 1 0

def powerNorm3 {R : Type u} [Arithmetic R] (f : Fin 3→Fin 3→R) : R :=
  f 0 0*(f 1 1*f 2 2 ⊖ f 1 2*f 2 1) ⊖ f 0 1*(f 1 0*f 2 2 ⊖ f 1 2*f 2 0)+
    f 0 2*(f 1 0*f 2 1 ⊖ f 1 1*f 2 0)

def smallAbove (j : Fin 4) (b : Fin 3) : Fin 4 :=
  ⟨if b.val<j.val then b.val else b.val+1,by split <;> have := b.isLt <;> omega⟩

def powerNorm4 {R : Type u} [Arithmetic R] (f : Fin 4→Fin 4→R) : R :=
  let m := fun j : Fin 4=>powerNorm3 (fun a b : Fin 3=>f a.succ (smallAbove j b))
  f 0 0*m 0 ⊖ f 0 1*m 1 + f 0 2*m 2 ⊖ f 0 3*m 3

def powerReceipts2 {d : Nat} (rel : PowerVec d 0) (rev : Bool) (tag : Int) : Bool :=
  let F := powerTape rel rev tag primaryFCoeffs 30
  let H := powerTape rel rev tag secondaryHCoeffs 92
  powerZero F && jetZero (powerNorm2 (fun (i j : Fin 2)=>powerMulH rel H i.val j.val))

def powerReceipts4 {d : Nat} (rel : PowerVec d 2) (rev : Bool) (tag : Int) : Bool :=
  let F := powerTape rel rev tag primaryFCoeffs 30
  let H := powerTape rel rev tag secondaryHCoeffs 92
  powerZero F && jetZero (powerNorm4 (fun (i j : Fin 4)=>powerMulH rel H i.val j.val))

end RKResearch.Certified.MixedResidue.AAFour
end
