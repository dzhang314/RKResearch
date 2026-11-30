module

public import Init

@[expose] public section
namespace RKResearch.ERK12FullBackwardSmallCore

open Lean

variable {R : Type u} [Grind.CommRing R]

/-- The two amplitudes of an actual one-line mask/tap cut cancel.
No clock inversion is needed for this cleared identity. -/
theorem threeMaskFactor (u v s t : R)
    (h₂ : v^2=2*s+2*t*u)
    (h₃ : v^3=2*u*s+3*t*u^2)
    (h₄ : v^4=2*u^2*s+4*t*u^3) :
    v^2*(v-u)^2=0 := by
  calc
    _ = v^4 - 2*u*v^3 + u^2*v^2 := by grind only
    _ = 0 := by rw [h₂,h₃,h₄]; grind only

/-- Two strict advances at an exactly common scalar clock force its
scalar model to zero when the sole genuine error has different reads. -/
theorem twoGhostScalarZero (f a x y : R)
    (split : ∀ p q : R, p*q=0 → p=0 ∨ q=0)
    (diff : x≠y) (hx : f+a*x=0) (hy : f+a*y=0) : f=0 := by
  have d : a*(x-y)=0 := by
    calc
      _ = (f+a*x)-(f+a*y) := by grind only
      _ = 0 := by rw [hx,hy]; grind only
  have ne : x-y≠0 := by grind only
  have a0 : a=0 := (split _ _ d).resolve_right ne
  rw [a0] at hx
  grind only

end RKResearch.ERK12FullBackwardSmallCore

#print axioms RKResearch.ERK12FullBackwardSmallCore.threeMaskFactor
#print axioms RKResearch.ERK12FullBackwardSmallCore.twoGhostScalarZero

