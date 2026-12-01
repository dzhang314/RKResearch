module
public import ERK12QZeroSquareArithmetic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

open QZeroSquare
variable {A : Type}

/-- Integer-scaled derivative-free cardinal primitive.
This is 420 J(X D/(X-g)) in the exact normalization of
CardinalPair.cardinalInput. Its powers and root-lift are
verified in a separate native module. -/
def cPrim (o : Ops A) (g x : A) : A :=
  let s := o.mul (o.int 132) g
  let q3 := sub o s (o.int 330)
  let q2 := o.add (o.mul s q3) (o.int 39600)
  let q1 := sub o (o.mul s q2) (o.int 2090880)
  let q0 := o.add (o.mul s q1) (o.int 45999360)
  sum o [
    o.mul q0 (j420 o x 1),
    o.mul (o.mul (o.int 132) q1) (j420 o x 2),
    o.mul (o.mul (o.int 17424) q2) (j420 o x 3),
    o.mul (o.mul (o.int 2299968) q3) (j420 o x 4),
    o.mul (o.int 303595776) (j420 o x 5)]

def rowCross (o : Ops A) (z : Nat → A) (a b d : Nat) : A :=
  sub o (o.mul (cPrim o (z d) (z b)) (jXD o (z a)))
    (o.mul (cPrim o (z d) (z a)) (jXD o (z b)))

def crossTerm (o : Ops A) (z : Nat → A) (a b d e f n : Nat) : A :=
  o.mul (o.mul (sub o (z e) (z f)) (rowCross o z a b d))
    (o.mul (o.mul (cPrim o (z e) (z a)) (cPrim o (z f) (z a))) (power o (z d) n))

/-- Cleared divided difference of an affine-polynomial condition:
d,e,f are the three surviving actual interior columns. -/
def affineRow (o : Ops A) (z : Nat → A) (a b d e f n : Nat) : A :=
  o.add (o.add (crossTerm o z a b d e f n) (crossTerm o z a b e f d n))
    (crossTerm o z a b f d e n)

def omitOne (a i : Nat) : Nat :=
  (((List.range 5).filter (fun j=>j != a))[i]?).getD 0

def omitTwo (a b i : Nat) : Nat :=
  (((List.range 5).filter (fun j=>j != a && j != b))[i]?).getD 0

/-- The first row of stage chronology is a, the second b,
and the third c. Row two omits a; row three omits a and b.
The arithmetic labels are not physical chronologies. -/
def tripleMatrix (o : Ops A) (z : Nat → A) (a b c i j : Nat) : A :=
  if i < 2 then
    affineRow o z a b (omitOne a 0) (omitOne a 1) (omitOne a (i+2)) j
  else
    affineRow o z a c (omitTwo a b 0) (omitTwo a b 1) (omitTwo a b 2) j

def tripleDet (o : Ops A) (z : Nat → A) (a b c : Nat) : A :=
  det3 o (tripleMatrix o z a b c)

def triplePass (a b c : Nat) : Bool :=
  Interval.away (tripleDet Interval.ops fineBox a b c)

end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
