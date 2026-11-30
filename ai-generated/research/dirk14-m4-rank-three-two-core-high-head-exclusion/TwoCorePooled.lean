module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.TwoCorePooled
open Lean.Grind
variable {R : Type} [CommRing R]

theorem pair_multiplied (p q n B r b s t : R)
    (h : (p*b*t+q*B*n)*s+p*q*n*r=0) :
    q*n*(B*s+p*r)= -p*b*t*s := by
  calc
    _ = (p*b*t+q*B*n)*s+p*q*n*r-p*b*t*s := by clear h; grind only
    _ = _ := by rw [h]; grind only

theorem same_ratio (q u n m s a t h : R)
    (h₁ : q*n*u = -s*a*t) (h₂ : q*m*u = -s*a*h) :
    q*u*(m*t-n*h)=0 := by
  calc
    _ = t*(q*m*u)-h*(q*n*u) := by clear h₁ h₂; grind only
    _ = _ := by rw [h₁,h₂]; grind only

end RKResearch.DIRK14.M4.TwoCorePooled
#print axioms RKResearch.DIRK14.M4.TwoCorePooled.pair_multiplied
#print axioms RKResearch.DIRK14.M4.TwoCorePooled.same_ratio

end
