module

public import Init

/-! Fraction-free three-site entrance and the complete small split-fibre check.
The actual rooted transfer and the characteristic-zero norm lifting are separate. -/

@[expose] public section
namespace RKResearch.ERK10AdjacentEigenlineThreeSite
open Lean.Grind
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {K : Type} [CommRing K]

def gate (x y t : K) : K := t*(x^2-4*x*y+y^2)+x*y*(x+y)

def f (u x y t : K) : K :=
  x*y*u^2+(2*t*(x+y)-7*x*y)*u+(6*t^2-8*t*(x+y)+12*x*y)
def d (x y t : K) : K := t*(x+y)-2*x*y
def e (x y t : K) : K := 6*t^2-7*t*(x+y)+8*x*y

/-- The two cubic-hull restrictions share a root in u; this identity
extracts the discriminator without inverting d, e, or a clock gap. -/
theorem fractionFree (u x y t : K) :
    (d x y t)^2*f u x y t
      -(x*y*(d x y t)*u+(2*t*(x+y)-7*x*y)*(d x y t)-x*y*(e x y t))
         *((d x y t)*u+e x y t)
      = -6*t*(x-t)*(y-t)*gate x y t := by
  unfold d e f gate
  grind only

private def lob37 (x : Nat) : Nat :=
  (5*x^4+27*x^3+19*x^2+23*x+1)%37
private def g37 (x y t : Nat) : Nat :=
  (t*(x*x+33*x*y+y*y)+x*y*(x+y))%37
private def roots : List Nat := [6,8,30,32]

/-- All four roots, not a specially chosen characteristic-zero embedding. -/
theorem split37 : (List.range 37).filter (fun x => lob37 x == 0) = roots := by decide

/-- Symmetry in x,y leaves twelve triples; this tests even both orders. -/
theorem allTriples37 :
    (roots.all (fun t => roots.all (fun x => roots.all (fun y =>
      (x == y || x == t || y == t || g37 x y t != 0))))) = true := by decide

end RKResearch.ERK10AdjacentEigenlineThreeSite
#print axioms RKResearch.ERK10AdjacentEigenlineThreeSite.fractionFree
#print axioms RKResearch.ERK10AdjacentEigenlineThreeSite.split37
#print axioms RKResearch.ERK10AdjacentEigenlineThreeSite.allTriples37
