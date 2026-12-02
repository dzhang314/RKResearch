module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.AffineTap
open Lean.Grind
variable {K : Type} [CommRing K]

theorem onlyFreeTap (a s h u v p₁ p₂ p₃ : K)
    (hu : u = 1+a*s) (hv : v = h+a*u) :
    s*p₁+u*p₂+v*p₃ =
      p₂+(h+a)*p₃+s*(p₁+a*p₂+a^2*p₃) := by
  rw [hv, hu]
  grind only

theorem affineCorrectionCancels (a b c l₁ l₂ l₃ e₁ e₂ e₃ s : K)
    (h : (b-a)*l₃=(b-c)*l₁+(c-a)*l₂) :
    (b-a)*((e₃+s*l₃)-(e₁+s*l₁))-(c-a)*((e₂+s*l₂)-(e₁+s*l₁))
      = (b-a)*(e₃-e₁)-(c-a)*(e₂-e₁) := by
  calc
    _ = (b-a)*(e₃-e₁)-(c-a)*(e₂-e₁)
          + s*((b-a)*l₃-((b-c)*l₁+(c-a)*l₂)) := by grind only
    _ = _ := by rw [h]; grind only

end RKResearch.DIRK14.M5.AffineTap

#print axioms RKResearch.DIRK14.M5.AffineTap.onlyFreeTap
#print axioms RKResearch.DIRK14.M5.AffineTap.affineCorrectionCancels
