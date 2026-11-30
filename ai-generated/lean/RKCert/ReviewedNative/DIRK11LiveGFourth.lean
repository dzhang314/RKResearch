module

/-! Cleared scalar identities for a live-G fourth-first DIRK11 row. -/@[expose] public section
namespace RKResearch.DIRK11LiveGFourth
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Ten/sixty denominator clearing of the two independent old numerator tests. -/
theorem numerator_wedge (p u chi : R) :
    (5*p)*((30*chi-3)*u)-(15*u)*(2*p-15*chi+3) =
      15*u*(5*(2*p+3)*chi-3*(p+1)) := by grind

/-- The actual two anchored primitive values at the normalized fourth. -/
theorem primitive_ratio (p u : R) :
    5*(2*p+3)*(3+5*p+10*u)-3*(p+1)*(15+20*p+30*u) =
      -10*(p^2-(p+6)*u) := by grind

/-- Exact polynomial relation for the shape Psi, Xi, with all coefficients cleared. -/
theorem primitive_shape (x p u : R) :
    10*(2*p+3)*(3*x^5+5*p*x^4+10*u*x^3)
       -2*((4*p+3)*x-p)*(15*x^4+20*p*x^3+30*u*x^2)
       +60*p*x*(x-1)*(x^3+p*x^2+u*x)
     = -20*x^3*(p^2-(p+6)*u) := by grind

/-- Coefficient determinant in the monic old-cubic power basis. The third
column is the actual anchored primitive divided by X and cleared by 12. -/
theorem old_cubic_projection (p s₀ s₁ s₂ : R) :
    let a := p^2
    let b := p*(p+6)
    let c := p+6
    let d := -c*s₀
    let e := a-c*s₁
    let f := b-c*s₂
    let g := -3*c*s₀
    let h := 6*a-3*c*s₁
    let i := 4*b-3*c*s₂
    a*(e*i-h*f)-d*(b*i-h*c)+g*(b*f-e*c) =
      -p^2*(p+6)*(2*p^3+(s₁-3*s₂-s₀)*p^2+(6*s₁-9*s₀)*p-18*s₀) := by
  dsimp
  grind

/-- The marked power at the first new ghost is independent of its zero-weight
status only in the last term: the actual old live donor is at clock one. -/
theorem ghost_power (r B p d G : R)
    (h₁ : B=p+d) (h₂ : G=p+r^2*d) :
    G=B+(r^2-1)*d := by rw [h₁,h₂]; grind

end RKResearch.DIRK11LiveGFourth
#print axioms RKResearch.DIRK11LiveGFourth.numerator_wedge
#print axioms RKResearch.DIRK11LiveGFourth.primitive_ratio
#print axioms RKResearch.DIRK11LiveGFourth.primitive_shape
#print axioms RKResearch.DIRK11LiveGFourth.old_cubic_projection
#print axioms RKResearch.DIRK11LiveGFourth.ghost_power
