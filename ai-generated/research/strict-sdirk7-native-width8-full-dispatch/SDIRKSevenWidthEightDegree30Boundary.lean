module
public import SDIRKSevenWidthEightDispatch
public import SDIRKSevenAllLiveEightCompiled
public import SDIRKSevenVisibleGhostEndpointCompiled
public import SDIRKSevenSingularFixedActualCompiled
public import SDIRKSevenSingularSpectralCompiled
public import SDIRKSevenHiddenAAActualCompiled
public import SDIRKSevenFourClockFinalGCompiled
public import SDIRKSevenFourClockRearA16Compiled
public import SDIRKSevenFourClockRearZ9Compiled

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open RKResearch.Certified.MixedResidue RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix
set_option autoImplicit false

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Fill every native replay slot using published small compiler
leaves except the two explicitly retained degree-30 unit tapes. -/
theorem widthEightGhostReplays_of_degree30_units
    (checkZ : singularUnitPassed false singularUnitsZ=true)
    (checkA : singularUnitPassed true singularUnitsA=true) : WidthEightGhostReplays := by
  refine ⟨visibleGhostExactReplays_compiled,compiledLiteralReceipt,repeatCompiledReceipt,?_,
    ⟨hiddenSimpleCheckedZ,hiddenSimpleCheckedG⟩,hiddenASpectralChecked,?_⟩
  · refine ⟨simpleGhostReplays_compiled,?_,singularSpectral_checked false,
      singularSpectral_checked true,checkZ,checkA⟩
    exact ⟨fixedSingularCheckedZ1,fixedSingularCheckedZ2,fixedSingularCheckedA1,fixedSingularCheckedA2⟩
  · exact ⟨fourClockGZChecked,fourGTail_checked,fourGNorm_checked,fourGUnit_checked,
      rearA16Replays_checked,rearZ9Replays_checked⟩

/-- Convenience boundary: only these two concrete arithmetic Bool
proofs remain explicit. The independently checked integer/modular
scripts are not silently imported as native compiler proofs. -/
theorem no_actual_width_eight_order_seven_of_degree30_units
    (checkZ : singularUnitPassed false singularUnitsZ=true)
    (checkA : singularUnitPassed true singularUnitsA=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) : False := by
  refine no_actual_width_eight_order_seven_of_replays
    ⟨aaJointSReplays_compiled,aaWholeFiberReplays_compiled,thirdPrimaryCompiled,thirdResidueCompiled,?_,?_,
      widthEightGhostReplays_of_degree30_units checkZ checkA⟩ ho ha hd hγ
  · intro two
    cases two
    · exact exceptionProj1_exact
    · exact exceptionProj2_exact
  · intro two
    cases two
    · exact exceptionResidue1_exact
    · exact exceptionResidue2_exact

#print axioms no_actual_width_eight_order_seven_of_degree30_units
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
