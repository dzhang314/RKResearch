module

/-! Denominator-free algebra for a forward/reverse cross on a first pure row. -/@[expose] public section
namespace RKResearch.DIRK11TwoPreFourthMixed
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The literal first ghost pays the dirty coefficient once. Subtract
the actual first primitive at the second ghost from its second primitive.
Both the dirty clock and the earlier physical ghost tap disappear. -/
theorem second_forward_ghost_cleared
    (x y ξ k l p d : R)
    (hfirst : 6*l*ξ*(ξ-y) = -y^3)
    (h1 : 2*(k*l*ξ+p*y+d*x)=x^2)
    (h2 : 3*(k*l*ξ^2+p*y^2+d*x^2)=x^3) :
    6*d*x*(x-y)=2*x^3-3*y*x^2+k*y^3 := by
  calc
    _ = 2*(3*(k*l*ξ^2+p*y^2+d*x^2))
         -3*y*(2*(k*l*ξ+p*y+d*x))-k*(6*l*ξ*(ξ-y)) := by grind
    _ = _ := by rw [h2,h1,hfirst]; grind

/-- Cancel the weighted taps only after this identity: no division by
either quadrature tap or by a clock is built into the scalar statement. -/
theorem marked_ratio_cleared
    (w₁ w₂ h₁ h₂ f₁ f₂ : R)
    (hW : w₁*h₁+w₂*h₂=0)
    (hF : w₁*f₁+w₂*f₂=0) :
    w₁*(h₁*f₂-h₂*f₁)=0 := by
  calc
    _ = f₂*(w₁*h₁+w₂*h₂)-h₂*(w₁*f₁+w₂*f₂) := by grind
    _ = _ := by rw [hW,hF]; grind

/-- Whole numerator when the anchored four-site nodal condition
expresses the first ghost number as (5*x-3)/(10*x-5). -/
theorem ordered_cross_factor (x d : R) :
    let J := 10*x-5
    let L := 5*x-3
    (6*d*x*(x*J-L)-2*x^3*J+3*L*x^2)*(2*L-J)*L*(L-J)
      -(2*x-1)*x*(x-1)*L^3*J =
    -x*(5*x-3)*(10*x^2-10*x+3)*
      ((12-30*x)*d+50*x^3-100*x^2+69*x-15) := by
  dsimp
  grind

/-- Remove the shared affine carrier without dividing by its coefficient. -/
theorem quartic_without_carrier (x d e : R)
    (hA : 12*(x-1)*(5*x-2)*d=10*x^2-12*x+3)
    (hB : (12-30*x)*e+50*x^3-100*x^2+69*x-15=0) :
    2*(x-1)*(50*x^3-100*x^2+69*x-15-6*(5*x-2)*(d+e))
      +10*x^2-12*x+3=0 := by
  calc
    _=2*(x-1)*((12-30*x)*e+50*x^3-100*x^2+69*x-15)
        -12*(x-1)*(5*x-2)*d+(10*x^2-12*x+3) := by grind
    _=0 := by rw [hA,hB]; grind

/-- Eliminate the same diagonal from the actual cubic-head and second rows. -/
theorem cubic_head_cleared (x y k d : R)
    (h2 : 6*d*x*(x-y)=2*x^3-3*y*x^2+k*y^3)
    (h3 : 12*d*x^2*(x-y)=3*x^4-4*y*x^3+k*y^4) :
    x^3*(x-2*y)+k*y^3*(2*x-y)=0 := by
  calc
    _ = 2*x*(2*x^3-3*y*x^2+k*y^3)-(3*x^4-4*y*x^3+k*y^4) := by grind
    _ = 0 := by rw [←h2,←h3]; grind

/-- Exact polynomial numerator of the cubic-head cross after the
anchored nodal relation, before canceling any chart-dependent factors. -/
theorem cubic_head_factor (x : R) :
    let J := 10*x-5
    let L := 5*x-3
    x^3*(x*J-2*L)*(2*L-J)*L*(L-J)
       +(2*x-1)*x*(x-1)*L^3*(2*x*J-L) =
       x*(5*x-3)*(10*x^2-12*x+3)^2*(10*x^2-10*x+3) := by
  dsimp
  grind

theorem second_forward_diagonal_factor (x : R) :
    (12-30*x)*(1-x)+50*x^3-100*x^2+69*x-15 =
    (5*x-1)*(10*x^2-12*x+3) := by grind

theorem affine_head_slope_factor (x y : R) :
    (2*y-1)*y*(y-1)*x*(3*x-2)
       -(2*x-1)*x*(x-1)*y*(3*y-2) =
    -x*y*(x-y)*(6*x*y-4*x-4*y+3) := by grind

end RKResearch.DIRK11TwoPreFourthMixed
#print axioms RKResearch.DIRK11TwoPreFourthMixed.second_forward_ghost_cleared
#print axioms RKResearch.DIRK11TwoPreFourthMixed.marked_ratio_cleared
#print axioms RKResearch.DIRK11TwoPreFourthMixed.ordered_cross_factor
#print axioms RKResearch.DIRK11TwoPreFourthMixed.quartic_without_carrier
#print axioms RKResearch.DIRK11TwoPreFourthMixed.cubic_head_cleared
#print axioms RKResearch.DIRK11TwoPreFourthMixed.cubic_head_factor
#print axioms RKResearch.DIRK11TwoPreFourthMixed.second_forward_diagonal_factor
#print axioms RKResearch.DIRK11TwoPreFourthMixed.affine_head_slope_factor
