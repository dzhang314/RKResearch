module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.OmittedQuartic
open Lean.Grind
variable {R : Type} [CommRing R]

theorem remove_diagonal (d a p j₁ j₂ : R)
    (h₁ : j₁=d*a*p) (h₂ : j₂=d*a^2*p) :
    j₂-a*j₁=0 := by
  rw [h₁,h₂]
  grind only

theorem binary_trace (x y p r : R)
    (h₁ : x*p+y*r=0) (h₂ : x*p^2+y*r^2=0) :
    x*p*(p-r)=0 := by
  calc
    _ = (x*p^2+y*r^2)-r*(x*p+y*r) := by clear h₁ h₂; grind only
    _ = 0 := by rw [h₁,h₂]; grind only

end RKResearch.DIRK14.M4.OmittedQuartic
#print axioms RKResearch.DIRK14.M4.OmittedQuartic.remove_diagonal
#print axioms RKResearch.DIRK14.M4.OmittedQuartic.binary_trace

end
