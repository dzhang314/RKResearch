module

public import Init

@[expose] public section
namespace RKResearch.ERK12InvariantTwoDormant

open Lean

variable {R : Type u} [Grind.CommRing R]

/-- The actual next-row tap and the one previous primitive amplitude
both cancel in the consecutive anchored moment test. This identity is
valid over rings, before any use of the no-zero-divisor implication. -/
theorem threeMomentFactor (u v a t : R)
    (h2 : v^2 = a*u^2 + 2*t*u)
    (h3 : v^3 = a*u^3 + 3*t*u^2)
    (h4 : v^4 = a*u^4 + 4*t*u^3) :
    v^2 * (v-u)^2 = 0 := by
  calc
    v^2 * (v-u)^2 = v^4 - 2*u*v^3 + u^2*v^2 := by grind only
    _ = 0 := by rw [h2,h3,h4]; grind only

/-- No adjacent distinct nonzero exact clock can follow the saturated
anchor and primitive kernel. All scalar hypotheses are denominator cleared. -/
theorem noFreshReceiver (u v a t : R)
    (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (hv : v ≠ 0) (hvu : v ≠ u)
    (h2 : v^2 = a*u^2 + 2*t*u)
    (h3 : v^3 = a*u^3 + 3*t*u^2)
    (h4 : v^4 = a*u^4 + 4*t*u^3) : False := by
  have hz := threeMomentFactor u v a t h2 h3 h4
  have hv2 : v^2 ≠ 0 := by
    intro h
    have g : v*v = 0 := by grind only
    exact (split _ _ g).elim hv hv
  have hs : (v-u)^2=0 := (split _ _ hz).resolve_left hv2
  have hh : (v-u)*(v-u)=0 := by grind only
  have d : v-u=0 := (split _ _ hh).elim id id
  exact hvu (by grind only)

end RKResearch.ERK12InvariantTwoDormant

#print axioms RKResearch.ERK12InvariantTwoDormant.threeMomentFactor
#print axioms RKResearch.ERK12InvariantTwoDormant.noFreshReceiver

