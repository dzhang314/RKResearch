module
public import SDIRKSevenAAFourFiniteProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.TowerVector

variable {R : Type u} [Arithmetic R]

/-- List normal form for a monic relation of degree `d+1`. Coefficients
may themselves be monic normal forms. All products retain this bound. -/
abbrev Vec (R : Type u) (d : Nat) := {p : List R // p.length≤d+1}

def splitTop : Nat → List R → List R × R
  | 0,a => ([],a.headD (numR 0))
  | _+1,[] => ([],numR 0)
  | d+1,c::cs => let q:=splitTop d cs; (c::q.1,q.2)

theorem split_len (d : Nat) (a : List R) : (splitTop d a).1.length≤d := by
  induction d generalizing a with
  | zero => simp [splitTop]
  | succ d ih =>
    cases a with
    | nil => simp [splitTop]
    | cons c cs => simpa [splitTop] using ih cs

theorem add_len (n : Nat) (a b : List R) (ha : a.length≤n) (hb : b.length≤n) :
    (addCoeffs a b).length≤n := by
  induction a generalizing b n with
  | nil => exact hb
  | cons c cs ih =>
    cases b with
    | nil => exact ha
    | cons e es =>
      cases n with
      | zero => simp at ha
      | succ n =>
        simp only [addCoeffs,List.length_cons,Nat.succ_le_succ_iff] at *
        exact ih n es ha hb

def gEmpty (d : Nat) : Vec R d := ⟨[],by simp⟩

def gScale {d : Nat} (zero : R→Bool) (a : R) (b : Vec R d) : Vec R d :=
  if zero a then gEmpty d else ⟨b.val.map (fun c=>a*c),by simpa using b.property⟩

def gShift {d : Nat} (zero : R→Bool) (rel a : Vec R d) : Vec R d :=
  if a.val.isEmpty then gEmpty d else
  let r:=splitTop d a.val
  ⟨addCoeffs (numR 0::r.1) (gScale zero r.2 rel).val,
    add_len _ _ _ (by simpa using split_len d a.val) (gScale zero r.2 rel).property⟩

def gAdd {d : Nat} (a b : Vec R d) : Vec R d :=
  ⟨addCoeffs a.val b.val,add_len _ _ _ a.property b.property⟩

def gNeg {d : Nat} (a : Vec R d) : Vec R d :=
  ⟨a.val.map (fun e=> -e),by simpa using a.property⟩

def gMul {d : Nat} (zero : R→Bool) (rel a b : Vec R d) : Vec R d :=
  a.val.foldr (fun c t => gAdd (gScale zero c b) (gShift zero rel t)) (gEmpty d)

def gConst {d : Nat} (c : R) : Vec R d := ⟨[c],by simp⟩

def gRoot (d : Nat) : Vec R (d+1) := ⟨[numR 0,numR 1],by simp⟩

@[implicit_reducible] def gOps {d : Nat} (zero : R→Bool) (rel : Vec R d) : Arithmetic (Vec R d) where
  intCast := fun n=>gConst (n:R)
  add := gAdd
  mul := gMul zero rel
  neg := gNeg
  inv := fun _=>gConst (numR 0)

def fill {d : Nat} (a : Vec R d) : List R :=
  a.val++List.replicate ((d+1)-a.val.length) (numR 0)

/-- Modular residue arithmetic, specialized later to p=13. Dummy inverse:
all actual divisions are checked by explicit products, not this operation. -/
@[implicit_reducible] def residueOps (p : Nat) : Arithmetic Nat where
  intCast := fromInt p
  add := fun a b=>(a+b)%p
  neg := fun a=>fromInt p (-(Int.ofNat a))
  mul := fun a b=>(a*b)%p
  inv := fun _=>0

end RKResearch.Certified.MixedResidue.TowerVector
end
