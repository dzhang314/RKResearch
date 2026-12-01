module
public import Init

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

/-- The finite calculation uses straight-line operations only;
the real interpretation is supplied by a separate soundness lemma. -/
structure Ops (A : Type) where
  int : Int → A
  add : A → A → A
  neg : A → A
  mul : A → A → A

variable {A : Type}

def sub (o : Ops A) (x y : A) : A := o.add x (o.neg y)

def power (o : Ops A) (x : A) : Nat → A
  | 0 => o.int 1
  | n+1 => o.mul x (power o x n)

def sum (o : Ops A) (xs : List A) : A := xs.foldr o.add (o.int 0)

def skip (i j : Nat) : Nat := if j < i then j else j+1

def det2 (o : Ops A) (M : Nat → Nat → A) : A :=
  sub o (o.mul (M 0 0) (M 1 1)) (o.mul (M 0 1) (M 1 0))

def det3 (o : Ops A) (M : Nat → Nat → A) : A :=
  o.add (sub o
    (o.mul (M 0 0) (det2 o (fun i j=>M (i+1) (skip 0 j))))
    (o.mul (M 0 1) (det2 o (fun i j=>M (i+1) (skip 1 j)))))
    (o.mul (M 0 2) (det2 o (fun i j=>M (i+1) (skip 2 j))))

def det4 (o : Ops A) (M : Nat → Nat → A) : A :=
  sub o (o.add (sub o
    (o.mul (M 0 0) (det3 o (fun i j=>M (i+1) (skip 0 j))))
    (o.mul (M 0 1) (det3 o (fun i j=>M (i+1) (skip 1 j)))))
    (o.mul (M 0 2) (det3 o (fun i j=>M (i+1) (skip 2 j)))))
    (o.mul (M 0 3) (det3 o (fun i j=>M (i+1) (skip 3 j))))

def dCoeffs : List Int := [-1,20,-120,300,-330,132]

def dCoeff (j : Nat) : Int := dCoeffs[j]?.getD 0

/-- Integer-scaled elementary primitive J(X^j)(x). -/
def j420 (o : Ops A) (x : A) (j : Nat) : A :=
  o.mul (o.int (Int.ofNat (420/(j+1)))) (power o x (j+1))

def jD (o : Ops A) (x : A) : A :=
  sum o ((List.range 6).map fun j=>o.mul (o.int (dCoeff j)) (j420 o x j))

def jXD (o : Ops A) (x : A) : A :=
  sum o ((List.range 6).map fun j=>o.mul (o.int (dCoeff j)) (j420 o x (j+1)))

def firstRow (o : Ops A) (a : A) (j : Nat) : A := j420 o a (j+1)

def anchorRow (o : Ops A) (a : A) (j : Nat) : A :=
  o.add (j420 o a j) (if j=0 then jD o a else o.int 0)

def factorRead (o : Ops A) (a x : A) (j : Nat) : A :=
  sub o (j420 o x (j+2)) (o.mul a (firstRow o x j))

def crossRow (o : Ops A) (a b : A) (j : Nat) : A :=
  sub o (o.mul (factorRead o a a j) (jXD o b)) (o.mul (factorRead o a b j) (jXD o a))

/-- Rank two if the earlier numeric zero paid the quotient anchor;
rank three if the original constant-head primitive is paid instead. -/
def pivotSize (early : Bool) : Nat := if early then 2 else 3

def constantRow (o : Ops A) (early : Bool) (a b : A) (i j : Nat) : A :=
  if i=0 then firstRow o a j else
  if i=1 && !early then anchorRow o a j else crossRow o a b j

def pivotDet (o : Ops A) (early : Bool) (m : Nat → Nat → A) : A :=
  if early then det2 o m else det3 o m

/-- Polynomial representatives of the Cramer basis. The common free
coordinate is the exact pivot determinant; no division occurs. -/
def scaledBasis (o : Ops A) (early : Bool) (m : Nat → Nat → A) (delta : A)
    (free j : Nat) : A :=
  let t := pivotSize early + free
  if j < pivotSize early then
    o.neg (pivotDet o early (fun r k=>m r (if k=j then t else k)))
  else if j=t then delta else o.int 0

def eval5 (o : Ops A) (p : Nat → A) (x : A) : A :=
  sum o ((List.range 5).map fun j=>o.mul (p j) (power o x j))

def primitiveX5 (o : Ops A) (p : Nat → A) (x : A) : A :=
  sum o ((List.range 5).map fun j=>o.mul (p j) (firstRow o x j))

def sampleU (j : Nat) : Int := if j=3 then 0 else 1
def sampleV (j : Nat) : Int :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | _ => 1

/-- Sample one of the four degree-three forms. In the early
branch each entry is from the homogeneous pencil; in the other
branch a single homogeneous kernel vector makes a three-column
horizontal rank test. -/
def sampleRead (o : Ops A) (early : Bool) (a : A) (K : Nat → Nat → A)
    (u v x : A) (column : Nat) : A :=
  if early then
    let p := K column
    sub o (o.mul u (primitiveX5 o p x))
      (o.mul v (o.mul (o.int 420) (o.mul x (o.mul (sub o x a) (eval5 o p x)))))
  else
    let p := fun j=>o.add (o.mul u (K 0 j)) (o.mul v (K 1 j))
    let l := o.mul (sub o x a) (eval5 o p x)
    if column=0 then primitiveX5 o p x else if column=1 then l else o.mul x l

def sampleSquare (o : Ops A) (early : Bool) (z : Nat → A) (a : Nat)
    (K : Nat → Nat → A) (skipRow column : Nat) : A :=
  let u := o.int (sampleU column)
  let v := o.int (sampleV column)
  det3 o (fun i j=>sampleRead o early (z a) K u v (z (skip a (skip skipRow i))) j)

def rankData (o : Ops A) (early : Bool) (z : Nat → A) (a b : Nat) : A × A :=
  let m := constantRow o early (z a) (z b)
  let d := pivotDet o early m
  (d,det4 o (sampleSquare o early z a (scaledBasis o early m d)))

/-- Uniform integer scale. Multiplication's bounds are rounded
outward with Euclidean floor and the negative floor of the negative. -/
def scale : Int := 10000000000000000000000000000000000000000000000000000000

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq

namespace Interval

def ofInt (n : Int) : Interval := ⟨scale*n,scale*n⟩

def add (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩

def neg (a : Interval) : Interval := ⟨-a.hi,-a.lo⟩

def mul (a b : Interval) : Interval :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s) / scale,- (-(max (max p q) (max r s)) / scale)⟩

def ops : Ops Interval := ⟨ofInt,add,neg,mul⟩

def away (a : Interval) : Bool := decide (0 < a.lo) || decide (a.hi < 0)

end Interval

def fineBox (j : Nat) : Interval :=
  match j with
  | 0 => ⟨848880518607165350639838930162674302064148175640019542,
           848880518607165350639838930162674302064148175640019543⟩
  | 1 => ⟨2655756032646428930981140590456168352972012641640776214,
           2655756032646428930981140590456168352972012641640776215⟩
  | 2 => ⟨4999999999999999999999999999999999999999999999999999999,
           5000000000000000000000000000000000000000000000000000001⟩
  | 3 => ⟨7344243967353571069018859409543831647027987358359223785,
           7344243967353571069018859409543831647027987358359223786⟩
  | 4 => ⟨9151119481392834649360161069837325697935851824359980457,
           9151119481392834649360161069837325697935851824359980458⟩
  | _ => Interval.ofInt 0

def rootNumerator (n : Int) : Int :=
    132*n^5-330*n^4*scale+300*n^3*scale^2-120*n^2*scale^3+20*n*scale^4-scale^5

def bracket (j : Nat) : Prop :=
  let a := fineBox j
  0 < a.lo ∧ a.lo < a.hi ∧ a.hi < scale ∧ rootNumerator a.lo * rootNumerator a.hi < 0

def checkPair (early : Bool) (a b : Nat) : Bool :=
  let (p,d) := rankData Interval.ops early fineBox a b
  p.away && d.away

end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
