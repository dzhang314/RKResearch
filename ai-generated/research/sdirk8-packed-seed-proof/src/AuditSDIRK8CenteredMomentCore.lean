module

public import AuditSDIRK8Q4CenteredMoment

import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.CenteredF

open IntegerPolyRootReplay

def dInt : Int := Int.ofNat (IntegerGuard.D/13)
def lambdaInt : Int := Int.ofNat IntegerGuard.Dlambda
def spotInt : Int := 80640 * 13^8

def fixedPairSum (j k : Int) : ZP := add (fixedSq j) (fixedSq k)
def fixedPairProd (j k : Int) : ZP := mul (fixedSq j) (fixedSq k)

def fixedA (j k : Int) : ZP :=
  add (sub (scale 35 (shift [1] 8)) (scale 45 (shift (fixedPairSum j k) 6)))
    (scale 63 (shift (fixedPairProd j k) 4))

def fixedB (j k : Int) : ZP :=
  add (sub (scale 45 (shift [1] 6)) (scale 63 (shift (fixedPairSum j k) 4)))
    (scale 105 (shift (fixedPairProd j k) 2))

def fixedC (j k : Int) : ZP :=
  add (sub (scale 63 (shift [1] 4)) (scale 105 (shift (fixedPairSum j k) 2)))
    (scale 315 (fixedPairProd j k))

/-- The moving moment has no cross term. The fixed moment has exactly
one product term, with scale, residue and low-degree polynomial. -/
def momentExpr (A B u : ZP) (tap : Int) (extra : Option (Int × ZP × ZP)) : Packing.Expr :=
  let e : Packing.Expr :=
    .minus (.coeff lambdaInt (.atom A)) (.coeff tap (.times (.atom u) (.atom B)))
  .plus (match extra with
    | none => e
    | some (s,p,C) => .plus e (.coeff s (.times (.atom p) (.atom C))))
    (.coeff spotInt (.atom IntegerGuard.ld))

theorem q4_expr_shared :
    momentExpr movingA movingB PrimitiveASquare.primitiveSquare Q4Data.tap none = q4Expr := rfl

def readExtra {K : Type*} [CommRing K] (x : K) : Option (Int × ZP × ZP) → K
  | none => 0
  | some (s,p,C) => (s : K) * (eval p x * eval C x)

theorem eval_moment {K : Type*} [CommRing K] {x : K} (root : eval P x = 0)
    {A B u q r : ZP} {tap k : Int} {extra : Option (Int × ZP × ZP)}
    (paid : PackedExprObservation.check 960 P (momentExpr A B u tap extra) q r k) :
    (lambdaInt : K)*eval A x - (tap : K)*(eval u x*eval B x) + readExtra x extra +
      (spotInt : K)*eval IntegerGuard.ld x = (k : K)*eval r x := by
  have h := PackedExprObservation.eval_at_root root paid
  cases extra with
  | none => simpa only [momentExpr, readExtra, Packing.read, add_zero] using h
  | some t =>
    rcases t with ⟨s,p,C⟩
    simpa only [momentExpr, readExtra, Packing.read] using h

/-- Restore the common d^8 without canceling d or any stage factor.
For the moving moment take the cross coefficient and its scale to be zero. -/
theorem clear_moment {K : Type*} [CommRing K]
    (d l a b c u v s t spot : K)
    (hs : d^2*s = l*u) (ht : d^4*t = l*v) :
    d^8*(l*a-s*b+t*c+spot) =
      l*(d^8*a-d^6*u*b+d^4*v*c)+d^8*spot := by
  calc
    _ = l*(d^8*a)-d^6*(d^2*s)*b+d^4*(d^4*t)*c+d^8*spot := by ring
    _ = _ := by rw [hs, ht]; ring

end RKResearch.Certified.SDIRK8ACWordWitness.CenteredF
