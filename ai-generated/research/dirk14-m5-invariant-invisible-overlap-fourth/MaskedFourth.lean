module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.MaskedFourth

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Fixed first-two moment comparison in the fourth marked-site row.
The real proof uses the separate nonzero fifth clock after this step. -/
theorem compare (a c d : K)
    (h0 : a*(1-2*d)=3*c) (h1 : a*(1-3*d)=4*c) :
    c= -(a*d) ∧ a*(1+d)=0 := by
  have hc : c= -(a*d) := by
    calc
      _ = 4*c-3*c := by grind only
      _ = a*(1-3*d)-a*(1-2*d) := by rw [h0,h1]
      _ = _ := by grind only
  refine ⟨hc, ?_⟩
  calc
    _ = a*(1-2*d)+3*a*d := by grind only
    _ = 3*c+3*a*d := by rw [h0]
    _ = _ := by rw [hc]; grind only

end RKResearch.DIRK14.M5.MaskedFourth

#print axioms RKResearch.DIRK14.M5.MaskedFourth.compare
