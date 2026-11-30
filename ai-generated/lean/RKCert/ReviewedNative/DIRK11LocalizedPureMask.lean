module

/-! Cleared local-mask bridges for the pointwise-zero DIRK11 one-dirty chart. -/@[expose] public section
namespace RKResearch.DIRK11LocalizedPureMask
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Relocation is literal even if the second original pure weight is zero. -/
theorem two_pure_relocate (b₁ b₂ k ki g₁ g₂ : R)
    (h₁ : g₁=k*b₁) (h₂ : g₁+g₂=0) (hu : k*ki=1) :
    b₁-ki*g₁=0 ∧ b₂-ki*g₂=b₁+b₂ := by
  have h₂' : g₂= -g₁ := by grind
  have h : ki*g₁=b₁ := calc
    ki*g₁=ki*(k*b₁) := by rw [h₁]
    _=b₁ := by grind
  constructor
  · rw [h]; grind
  · rw [h₂']; grind

/-- The two ghost entries are exact products of the other nonzero head
and the first pure entry; over fields neither can vanish. -/
theorem two_head_entries (g a b h j : R)
    (pure : g+a+b=0) (head : a*h+b*j=0) :
    a*(h-j)=g*j ∧ b*(j-h)=g*h := by
  constructor <;> grind

/-- The physical grouped head survives masking, not a squared-head assertion. -/
theorem group_head (b₁ b₂ b₃ g₁ g₂ g₃ h₁ h₂ h₃ ki : R)
    (b : b₁*h₁+b₂*h₂+b₃*h₃=0)
    (g : g₁*h₁+g₂*h₂+g₃*h₃=0) :
    (b₁-ki*g₁)*h₁+(b₂-ki*g₂)*h₂+(b₃-ki*g₃)*h₃=0 := by
  calc
    (b₁-ki*g₁)*h₁+(b₂-ki*g₂)*h₂+(b₃-ki*g₃)*h₃ =
      b₁*h₁+b₂*h₂+b₃*h₃-ki*(g₁*h₁+g₂*h₂+g₃*h₃) := by grind
    _=0 := by rw [b,g]; grind

/-- The early physical quotient subtraction is valid with original b=0.
The displayed identity is cleared by 12. -/
theorem early_departure (x y b g : R) :
    12*(x+y)*g + b*x^3*(x-2*y)-18*x*g =
       (2*y-x)*(6*g-x^3*b) := by grind

end RKResearch.DIRK11LocalizedPureMask
#print axioms RKResearch.DIRK11LocalizedPureMask.two_pure_relocate
#print axioms RKResearch.DIRK11LocalizedPureMask.two_head_entries
#print axioms RKResearch.DIRK11LocalizedPureMask.group_head
#print axioms RKResearch.DIRK11LocalizedPureMask.early_departure
