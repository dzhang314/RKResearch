module

/-! Undivided fourth and next-event identities for one pre-fourth ghost. -/@[expose] public section
namespace RKResearch.DIRK11OnePreFourthFinite
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The genuine squared-output row at the fourth scales to a quadratic
without dividing by the fourth weighted G coordinate. -/
theorem fourth_quadratic (R₀ I K gamma d g j : R)
    (hp : d*R₀=I+K*gamma) (h2 : j=d*g) :
    R₀*j-(I+K*gamma)*g=0 := by rw [h2,←hp]; grind

/-- No division by a clock difference or a diagonal is used in the
next unweighted ghost's marked equation. -/
theorem next_ghost_mark (q r B p d C T : R)
    (comm : C=(r-q)*(B-d)+(q-1)*p)
    (mark : T=q^2*B+(1-q^2)*p+(r^2-q^2)*d) :
    q^2*B+(1-q^2)*p+(r+q)*((r-q)*B+(q-1)*p-C)-T=0 := by
  rw [comm,mark]
  grind

/-- The marked pure fifth can use the first-ghost, fourth, and own
physical columns even when a tap or the G-entry vanishes. -/
theorem next_pure_mark (q a p t d u g m : R)
    (low : g=p+t+d*u)
    (mark : m=q^2*p+t+a^2*d*u) :
    m=q^2*g+(1-q^2)*t+(a^2-q^2)*d*u := by
  rw [low,mark]
  grind

end RKResearch.DIRK11OnePreFourthFinite
#print axioms RKResearch.DIRK11OnePreFourthFinite.fourth_quadratic
#print axioms RKResearch.DIRK11OnePreFourthFinite.next_ghost_mark
#print axioms RKResearch.DIRK11OnePreFourthFinite.next_pure_mark
