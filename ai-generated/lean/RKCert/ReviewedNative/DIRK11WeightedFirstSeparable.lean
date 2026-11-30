module

/-! Division-free first-ghost Möbius transform. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstSeparable
open Lean.Grind
variable {R : Type} [CommRing R]

def g0 (p : R) := 6*(p+1)
def g1 (p l m : R) := 5*p+6-(18*p+30)*l+(12*p+24)*m
def g2 (p l m : R) := 2*p*l-(7*p+6)*m-p
def g3 (p m : R) := p*m

/-- Full homogeneous cubic at r=(1−μt)/(1−ℓt), before field inversion. -/
theorem mobius_cubic (p l m t : R) :
    let a := 1-m*t
    let b := 1-l*t
    let v := l*a-m*b
    let c := ((8*p+6)*a-2*p*b)*v-p*a*(a-b)
    c*(v+a-b)-10*(2*p+3)*(a-b)*v^2 =
      (l-m)^2*(g3 p m*t^3+g2 p l m*t^2+g1 p l m*t+g0 p) := by
  dsimp [g0,g1,g2,g3]
  grind

theorem ghost_cubic_at_minus_one (p l m : R) :
    g0 p-g1 p l m+g2 p l m-g3 p m=10*(2*p+3)*(l-m) := by
  dsimp [g0,g1,g2,g3]
  grind

theorem ghost_cubic_at_inverse_pole (p l m : R) :
    g3 p m+l*g2 p l m+l^2*g1 p l m+l^3*g0 p =
      (l-m)*(1-4*l)*(3*(p+2)*l-p) := by
  dsimp [g0,g1,g2,g3]
  grind

/-- Homogeneous embedding into a monic polynomial uses no inversion
of a generic leading coefficient. -/
theorem scale_to_monic_cubic (c₀ c₁ c₂ c₃ x : R)
    (h : c₃*x^3+c₂*x^2+c₁*x+c₀=0) :
    (c₃*x)^3+c₂*(c₃*x)^2+(c₁*c₃)*(c₃*x)+c₀*c₃^2=0 := by
  calc
    _=c₃^2*(c₃*x^3+c₂*x^2+c₁*x+c₀) := by
      clear h
      grind
    _=0 := by rw [h]; grind

end RKResearch.DIRK11WeightedFirstSeparable
#print axioms RKResearch.DIRK11WeightedFirstSeparable.mobius_cubic
#print axioms RKResearch.DIRK11WeightedFirstSeparable.ghost_cubic_at_minus_one
#print axioms RKResearch.DIRK11WeightedFirstSeparable.ghost_cubic_at_inverse_pole
#print axioms RKResearch.DIRK11WeightedFirstSeparable.scale_to_monic_cubic
