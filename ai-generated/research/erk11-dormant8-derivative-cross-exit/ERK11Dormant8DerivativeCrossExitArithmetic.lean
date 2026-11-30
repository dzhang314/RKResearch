module

/-! Scalar determinant unit clearing and actual ordinary residue witnesses. -/@[expose] public section
namespace RKResearch.ERK11Dormant8DerivativeCrossExitArithmetic
open Lean.Grind

theorem singularCrossUnit {R : Type} [CommRing R]
    (a b c d u : R) (h₁ : u*a=1) (h₂ : a*d-b*c=0) :
    d=u*b*c := by
  have hc : a*d=b*c := by grind
  calc
    d = (u*a)*d := by rw [h₁]; grind
    _ = u*(a*d) := by grind
    _ = _ := by rw [hc]; grind

theorem actualOrdinaryDifferences :
    ((8 : Int) % 29) ≠ 0 ∧ ((21 : Int) % 29) ≠ 0 := by decide

end RKResearch.ERK11Dormant8DerivativeCrossExitArithmetic
#print axioms RKResearch.ERK11Dormant8DerivativeCrossExitArithmetic.singularCrossUnit
#print axioms RKResearch.ERK11Dormant8DerivativeCrossExitArithmetic.actualOrdinaryDifferences
