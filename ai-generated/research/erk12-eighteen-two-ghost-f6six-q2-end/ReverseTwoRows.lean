module

public import Init

@[expose] public section
namespace RKResearch.ERK12GhostOriginReverseTwoRows

open Lean

/-- Cleared quadratic and cubic primitive at the second retained row,
after the actual first ordinary reflected clock is t. -/
theorem reverseSecond {R : Type u} [Grind.CommRing R]
    (s t z m : R)
    (h₁ : m=s-z) (h₂ : 2*t*m=s^2-t*z) (h₃ : 3*t^2*m=s^3-t^2*z) :
    s*(s-t)^2=0 ∧ t*z=2*t*s-s^2 := by
  have h : t*z=2*t*s-s^2 := by rw [h₁] at h₂; grind only
  refine ⟨?_,h⟩
  calc
    _ = s^3-3*t^2*s+2*t*(t*z) := by rw [h]; grind only
    _ = 0 := by rw [h₁] at h₃; grind only

theorem zeroSecond {R : Type u} [Grind.CommRing R] (t z m : R)
    (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0) (ht : t≠0)
    (h₁ : m=0-z) (h₂ : 2*t*m=0^2-t*z) (h₃ : 3*t^2*m=0^3-t^2*z) :
    z=0 := by
  have h := (reverseSecond 0 t z m h₁ h₂ h₃).2
  have hh : t*z=0 := by grind only
  exact (split _ _ hh).resolve_left ht

theorem repeatedSecond {R : Type u} [Grind.CommRing R] (t z m : R)
    (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0) (ht : t≠0)
    (h₁ : m=t-z) (h₂ : 2*t*m=t^2-t*z) (h₃ : 3*t^2*m=t^3-t^2*z) :
    z=t := by
  have h := (reverseSecond t t z m h₁ h₂ h₃).2
  have hh : t*(z-t)=0 := by grind only
  have hz := (split _ _ hh).resolve_left ht
  grind only

theorem twoAmplitudePools {R : Type u} [Grind.CommRing R] (a b x y : R)
    (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0) (hxy : x≠y)
    (first : a+b=0) (second : a*x+b*y=0) :
    a=0 ∧ b=0 := by
  have h : a*(x-y)=0 := by grind only
  have ha := (split _ _ h).resolve_right (by grind only)
  exact ⟨ha,by grind only⟩

end RKResearch.ERK12GhostOriginReverseTwoRows

#print axioms RKResearch.ERK12GhostOriginReverseTwoRows.reverseSecond
#print axioms RKResearch.ERK12GhostOriginReverseTwoRows.zeroSecond
#print axioms RKResearch.ERK12GhostOriginReverseTwoRows.repeatedSecond
#print axioms RKResearch.ERK12GhostOriginReverseTwoRows.twoAmplitudePools
