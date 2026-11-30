module

/-! Inverse-free scalar receipts for the exactly-three fourth-number contact. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3FourthContact
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Exact fixed-cap synthetic division at the old paid fourth number. -/
theorem known_fourth_number_division
    (x c₀ c₁ c₂ c₃ : R) (h : c₀+c₁+c₂+c₃=0) :
    c₀+c₁*x+c₂*x^2+c₃*x^3 =
      (x-1)*((c₁+c₂+c₃)+(c₂+c₃)*x+c₃*x^2) := by
  have hc : c₀=-(c₁+c₂+c₃) := by grind
  rw [hc]
  clear h hc
  grind

/-- Deflate the actual first ghost from the recovered contact quadratic. -/
theorem known_first_ghost_root_division
    (r s f₀ f₁ f₂ : R) (hr : f₀+f₁*r+f₂*r^2=0) :
    f₀+f₁*s+f₂*s^2 = (s-r)*(f₁+f₂*(s+r)) := by
  have h : f₀=-(f₁*r+f₂*r^2) := by grind
  rw [h]
  clear hr h
  grind

/-- The affine obstruction must vanish at one of the two surviving
second-row placements; this form keeps the contact quadratic leader cleared. -/
theorem two_second_placements
    (r s f₁ f₂ e₀ e₁ : R)
    (he : e₀+e₁*s=0) (hs : s=1 ∨ f₁+f₂*(s+r)=0) :
    (e₀+e₁)*(f₂*e₀-e₁*(f₁+r*f₂))=0 := by
  rcases hs with h | h
  · rw [h] at he
    have he1 : e₀+e₁=0 := by grind
    rw [he1]
    grind
  · have hs' : f₁+r*f₂=-(f₂*s) := by grind
    rw [hs']
    calc
      _=(e₀+e₁)*f₂*(e₀+e₁*s) := by
          clear h he hs'
          grind
      _=0 := by rw [he]; grind

end RKResearch.DIRK11WeightedFirstK3FourthContact

#print axioms RKResearch.DIRK11WeightedFirstK3FourthContact.known_fourth_number_division
#print axioms RKResearch.DIRK11WeightedFirstK3FourthContact.known_first_ghost_root_division
#print axioms RKResearch.DIRK11WeightedFirstK3FourthContact.two_second_placements
