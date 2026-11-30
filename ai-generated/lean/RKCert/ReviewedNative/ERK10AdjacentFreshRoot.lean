module

public import Init
/-! Exact Bezout gates for the singular fresh-root test (the normalized
zero-clock moments at s=2,3,4,5). The unspecialized norm elimination is
the independent rational replay. -/

@[expose] public section
namespace RKResearch.ERK10AdjacentFreshRoot
open Lean.Grind
variable {K : Type} [CommRing K]
def lob (x : K) : K := 42*x^4-84*x^3+56*x^2-14*x+1
theorem missingAt2 (x : K) :
  ((-10)+x*(50+x*((-81)+x*(42+x*0))))*(0+x*(0+x*((-14)+x*0)))+lob x*(1+x*(14+x*0))=1 := by
  unfold lob
  grind only

theorem missingAt3 (x : K) :
  (50+x*((-221)+x*(336+x*((-168)+x*0))))*(14+x*(0+x*(784+x*((-42)+x*0))))+lob x*(3+x*(3136+x*((-168)+x*0)))=703 := by
  unfold lob
  grind only

theorem missingAt4 (x : K) :
  ((-27)+x*(112+x*((-168)+x*(84+x*0))))*(1+x*((-112)+x*(0+x*((-84)+x*0))))+lob x*(224+x*(0+x*(168+x*0)))=197 := by
  unfold lob
  grind only

theorem missingAt5 (x : K) :
  (1+x*((-4)+x*(6+x*((-3)+x*0))))*(0+x*(14+x*0))+lob x*(1+x*0)=1 := by
  unfold lob
  grind only
end RKResearch.ERK10AdjacentFreshRoot
#print axioms RKResearch.ERK10AdjacentFreshRoot.missingAt2
#print axioms RKResearch.ERK10AdjacentFreshRoot.missingAt3
#print axioms RKResearch.ERK10AdjacentFreshRoot.missingAt4
#print axioms RKResearch.ERK10AdjacentFreshRoot.missingAt5
