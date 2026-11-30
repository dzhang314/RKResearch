module

/-! Cleared shape identities for two singular live-G fourth charts. -/@[expose] public section
namespace RKResearch.DIRK11LiveGRankShapes
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Discriminant of the quadratic factor. A repeated factor with live p and
p+6 forces exactly p=-2 in a field. -/
theorem quadratic_discriminant (p u : R)
    (h : (p+6)*u=p^2) :
    (p+6)*(p^2-4*u)=p^2*(p+2) := by
  calc
    _=(p+6)*p^2-4*((p+6)*u) := by grind
    _=_ := by rw [h]; grind

/-- The top coefficient of X B-C equals 1/5 exactly at p=-2
when the 4*ell-1 lost factor has already been paid. -/
theorem top_rank_shape (p ell : R) :
    12*(p+2)*ell+p-2*(2*p+3) =
      3*(p+2)*(4*ell-1) := by grind

/-- Old cubic residual specialized at the repeated-root shape. -/
theorem repeat_pencil (s₀ s₁ s₂ : R) :
    let p : R := -2
    2*p^3+(s₁-3*s₂-s₀)*p^2+(6*s₁-9*s₀)*p-18*s₀ =
      -4*(4+3*s₂+2*s₁+s₀) := by
  dsimp
  grind

end RKResearch.DIRK11LiveGRankShapes
#print axioms RKResearch.DIRK11LiveGRankShapes.quadratic_discriminant
#print axioms RKResearch.DIRK11LiveGRankShapes.top_rank_shape
#print axioms RKResearch.DIRK11LiveGRankShapes.repeat_pencil
