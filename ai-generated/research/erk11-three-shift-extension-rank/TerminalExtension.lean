module

public import Init

@[expose] public section
namespace ERKThreeShiftExtension
open Lean.Grind
universe u
/-- Elimination for the last two physical slots. Terminal residuals of the
one new row impose hRank, and the two preceding adjoints impose h₁,h₂.
No divisions, characteristic assumptions, or positive order are needed here. -/
theorem terminalEdge {K : Type u} [CommRing K] (a u v x y z h : K)
    (hRank : (1-v)*(y*y-x*z)=y*z)
    (h₁ : (1-u)*a*x=(3*a-h)*y)
    (h₂ : (1-u)*a*y=(4*a-h)*z) :
    a*(u-v)*y*z=0 := by
  have e₁ : (1-u)*a*x*z = (3*a-h)*y*z := by grind
  have e₂ : (1-u)*a*y*y = (4*a-h)*z*y := by grind
  have e₃ : (1-u)*a*(y*y-x*z)=a*y*z := by grind
  have e₄ : (1-u)*a*((1-v)*(y*y-x*z))=(1-u)*a*(y*z) := by rw [hRank]
  have e₅ : (1-v)*((1-u)*a*(y*y-x*z))=(1-v)*(a*y*z) := by rw [e₃]
  grind
#print axioms terminalEdge
end ERKThreeShiftExtension
