module

/-! Exact low-degree coefficient identities for a first pre-fourth ghost. -/@[expose] public section
namespace RKResearch.DIRK11ForeignFirstAmplitude
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Clearing 24 in the real IP fit gives a cubic with live highest
coefficient 24*s₀, independent of the driver unknowns. -/
theorem slope_cubic (ell mu s₀ s₁ s₂ : R) :
    let A := 2*s₁*mu-s₀
    (1-3*ell)*(1-4*ell)*(A+2*ell*s₀)+24*mu^3-6*(1-4*ell)*s₂*mu^2 =
      A+24*mu^3-6*s₂*mu^2+
        (2*s₀-7*A+24*s₂*mu^2)*ell+(12*A-14*s₀)*ell^2+24*s₀*ell^3 := by
  dsimp
  grind

/-- The degree-two coefficient remains live when just one of the two
higher old coefficients is zero. -/
theorem amplitude_degree_two (s₀ s₁ s₂ : R) :
    let A := -96*s₂^2*s₁*s₀^2+20*s₂*s₁^3*s₀+576*s₂*s₀^3-80*s₁^2*s₀^2
    (s₂=0 → A= -80*s₁^2*s₀^2) ∧ (s₁=0 → A=576*s₂*s₀^3) := by
  dsimp
  constructor <;> intro h <;> rw [h] <;> grind

/-- If both higher coefficients are zero, the degree-three coefficient
is still a nonzero rational scale of s₀ cubed in characteristic zero. -/
theorem amplitude_degree_three (s₀ s₁ s₂ : R)
    (h₁ : s₁=0) (h₂ : s₂=0) :
    96*s₂^2*s₁^2*s₀-16*s₂*s₁^4-1152*s₂*s₁*s₀^2
      +112*s₁^3*s₀+3456*s₀^3=3456*s₀^3 := by
  rw [h₁,h₂]
  grind

end RKResearch.DIRK11ForeignFirstAmplitude
#print axioms RKResearch.DIRK11ForeignFirstAmplitude.slope_cubic
#print axioms RKResearch.DIRK11ForeignFirstAmplitude.amplitude_degree_two
#print axioms RKResearch.DIRK11ForeignFirstAmplitude.amplitude_degree_three
