module

public import D13ShortKernelBase

/-! Division-free finite arithmetic for the literal twelve-site cofactors.
A rational literal constructor uses a successor-coded denominator. The
same coefficient program runs in the real field and in outward boxes. -/

@[expose] public section
namespace D13RationalRoot.PhysicalIntervals

structure Ops (α : Type) where
  q : Int → Nat → α
  add : α → α → α
  neg : α → α
  mul : α → α → α

def boxOps : Ops Box :=
  ⟨fun a d => Box.literal a (d+1), Box.add, Box.neg, Box.mul⟩

def sq (o : Ops α) (a : α) : α := o.mul a a
def sub (o : Ops α) (a b : α) : α := o.add a (o.neg b)

def horner (o : Ops α) (x : α) : List α → α
  | [] => o.q 0 0
  | a :: p => o.add a (o.mul x (horner o x p))

def grow (o : Ops α) (x carry : α) : List α → List α
  | [] => [carry]
  | a :: p => sub o carry (o.mul x a) :: grow o x a p

def coeffs (o : Ops α) : List α → List α
  | [] => [o.q 1 0]
  | x :: t => grow o x (o.q 0 0) (coeffs o t)

def mass (o : Ops α) (k : Nat) : List α → α
  | [] => o.q 0 0
  | a :: p => o.add (o.mul (o.q 1 k) a) (mass o (k+1) p)

def del (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (j ≠ i))

def cof (o : Ops α) (x : Fin n → α) (i : Fin n) : α :=
  mass o 0 (coeffs o ((del i).map x))

def diffProd (o : Ops α) (x : Fin n → α) (i : Fin n) : α :=
  ((del i).map fun j => sub o (x i) (x j)).foldr o.mul (o.q 1 0)

def narrowNum (i : Fin 4) : Int :=
  #[198710642758350,469951523290580,723379762739512,912498753641445][i.val]!

def narrowDenom : Nat := 10^15

def rootEnd (i : Fin 4) (upper : Bool) : Box :=
  Box.literal (narrowNum i + if upper then 1 else 0) narrowDenom

def rootWindow (i : Fin 4) : Box :=
  ⟨(rootEnd i false).lo,(rootEnd i true).hi⟩

def side (s : Bool) (b : Box) : Prop :=
  if s then 0 < b.lo else b.hi < 0

instance (s : Bool) (b : Box) : Decidable (side s b) := by
  cases s <;> unfold side <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> infer_instance

def cofSide (i : Fin 12) : Bool := !(i.val == 9 || i.val == 11)
def diffSide (i : Fin 12) : Bool :=
  #[false,true,true,false,true,false,false,true,true,false,true,false][i.val]!

/-- Literal restoration denominator, with a=1-r₂,b=1-r₃ and c=1-r₁. -/
def sigma (o : Ops α) (a b c : α) : α :=
  let ca := sub o c a
  let cb := sub o c b
  let B := o.mul (o.mul c ca) cb
  let dB := o.add (o.add (o.mul ca cb) (o.mul c ca)) (o.mul c cb)
  o.mul (o.mul (o.q 2 0) B) dB

/-- Seven exact denominator factors of the eight-stage old bank. -/
def poles (o : Ops α) (r : α) : List α :=
  let one := o.q 1 0
  let r2 := sq o r
  [r, o.add r one, sub o r one, sub o (o.mul (o.q 3 0) r) (o.q 2 0),
   sub o (o.mul (o.q 16 0) r) (o.q 5 0),
   o.add (sub o (o.mul (o.q 5 0) r2) (o.mul (o.q 5 0) r)) one,
   o.add (sub o (o.mul (o.q 32 0) r2) (o.mul (o.q 32 0) r)) (o.q 7 0)]

/-- Shrink a checked causal read matrix by one Gaussian row pivot. -/
def schur (o : Ops α) (ip : α) (A : Fin (n+1) → Fin (n+1) → α)
    (i j : Fin n) : α :=
  sub o (A i.succ j.succ) (o.mul (o.mul (A i.succ 0) ip) (A 0 j.succ))

def pivotCheck : {n : Nat} → (Fin n → Fin n → Box) → Bool
  | 0, _ => true
  | _+1, A =>
    match (A 0 0).inv? with
    | none => false
    | some iv => pivotCheck (schur boxOps iv A)

def powers (o : Ops α) (y : α) : Nat → α
  | 0 => o.q 1 0
  | k+1 => o.mul y (powers o y k)

def feature (o : Ops α) (y g h : α) (m : Nat) : α :=
  if m < 6 then powers o y m else if m=6 then g else if m=7 then h else o.mul y h

def swap36 (m : Nat) : Nat := if m=3 then 6 else if m=6 then 3 else m

def causalMatrix (o : Ops α) (Y G H : Fin 9 → α) {n : Nat} (hn : n≤9)
    (i j : Fin n) : α :=
  let k := j.castLE hn
  feature o (Y k) (G k) (H k) (swap36 i.val)

end D13RationalRoot.PhysicalIntervals
