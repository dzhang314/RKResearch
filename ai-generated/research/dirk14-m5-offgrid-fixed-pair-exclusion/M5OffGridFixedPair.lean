module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5OffGridFixedPair

open Lean.Grind

variable {R : Type} [CommRing R]

theorem proportionalAffineDet (b₀ b₁ u v : R) :
    (u*b₀)*(v*b₁) - (u*b₁)*(v*b₀) = 0 := by
  grind only

theorem homogeneousQuadratic (a b c x k₀ k₁ : R) (hx : k₁*x = -k₀) :
    k₁*k₁*(a+b*x+c*x*x) = a*k₁*k₁ - b*k₀*k₁ + c*k₀*k₀ := by
  have h1 := congrArg (fun z : R => b*k₁*z) hx
  have h2 := congrArg (fun z : R => c*z*z) hx
  grind only

theorem homogeneousCubic (a b c d x k₀ k₁ : R) (hx : k₁*x = -k₀) :
    k₁^3*(a+b*x+c*x*x+d*x*x*x) =
      a*k₁^3 - b*k₀*k₁*k₁ + c*k₀*k₀*k₁ - d*k₀*k₀*k₀ := by
  have h1 := congrArg (fun z : R => b*k₁*k₁*z) hx
  have h2 := congrArg (fun z : R => c*k₁*z*z) hx
  have h3 := congrArg (fun z : R => d*z*z*z) hx
  grind only

theorem exactPairRegimeBudget :
    (1:Nat)+2=3 ∧ 2+3=5 ∧ 5-4=1 ∧ 4+1=5 ∧ 720*15=10800 := by decide

end RKResearch.DIRK14.M5OffGridFixedPair

#print axioms RKResearch.DIRK14.M5OffGridFixedPair.proportionalAffineDet
#print axioms RKResearch.DIRK14.M5OffGridFixedPair.homogeneousQuadratic
#print axioms RKResearch.DIRK14.M5OffGridFixedPair.homogeneousCubic
