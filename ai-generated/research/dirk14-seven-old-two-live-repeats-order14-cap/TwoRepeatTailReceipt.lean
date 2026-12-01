module

public import Init

public section

namespace TwoRepeatTailReceipt

/-- Sparse symbolic coefficients, using Kronecker keys of base seven.
    Each variable exponent in the products checked below is less than seven. -/
abbrev Poly := List (Nat × Int)

def addTerm (t : Nat × Int) : Poly → Poly
  | [] => if t.2 == 0 then [] else [t]
  | v :: vs =>
    if t.2 == 0 then v :: vs else
    if t.1 == v.1 then
      if t.2 + v.2 == 0 then vs else (t.1, t.2 + v.2) :: vs
    else if t.1 < v.1 then t :: v :: vs
    else v :: addTerm t vs

def add (p q : Poly) : Poly := q.foldl (fun a b => addTerm b a) p
def scale (c : Int) (p : Poly) : Poly :=
  if c == 0 then [] else p.map (fun (k,a) => (k,c*a))
def sub (p q : Poly) : Poly := add p (scale (-1) q)
def mul (p q : Poly) : Poly :=
  p.foldl (fun a (i,n) => q.foldl (fun b (j,m) => addTerm (i+j,n*m) b) a) []
def square (p : Poly) : Poly := mul p p
def cube (p : Poly) : Poly := mul (square p) p
def varPoly (i : Nat) : Poly := [(7^i,1)]

def a : Poly := varPoly 0
def b : Poly := varPoly 1
def y : Poly := varPoly 2
def z : Poly := varPoly 3

def support (A Y Z : Poly) : Poly :=
  add (sub (square A) (scale 2 (mul A (add Y Z)))) (scale 6 (mul Y Z))

def rawCross : Poly :=
  sub (mul (mul (sub (scale 3 y) a) (sub z b)) (support b a z))
      (mul (mul (sub (scale 3 z) a) (sub y b)) (support b a y))

theorem exactFourColumnFactor :
    rawCross =
      mul (sub y z) (add (scale 3 (cube (sub a b)))
        (mul (sub b (scale 3 a)) (support a y z))) := by
  decide +kernel

theorem exactTwoEndDifference :
    sub (support a y z) (support y a z) =
      mul (sub a y) (sub (add a y) (scale 8 z)) := by
  decide +kernel

theorem exactTwoEndConsequence :
    add (scale 8 (sub (square a) (scale 2 (mul a y))))
        (mul (add a y) (sub (scale 6 y) (scale 2 a))) =
      scale 6 (square (sub a y)) := by
  decide +kernel

#print axioms exactFourColumnFactor
#print axioms exactTwoEndDifference
#print axioms exactTwoEndConsequence

end TwoRepeatTailReceipt
