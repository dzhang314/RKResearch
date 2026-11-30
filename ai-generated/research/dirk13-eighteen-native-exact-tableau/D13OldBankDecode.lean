module

public import D13OldBankDecodePower0
public import D13OldBankDecodePower1
public import D13OldBankDecodePower2
public import D13OldBankDecodeModes

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Old

open D13RationalRoot.PhysicalIntervals
open RKResearch.Certified.Graded.DIRK13Density
open RKResearch.Certified.Graded.DIRK13Hermite
open Polynomial
open scoped Polynomial Matrix BigOperators
open DualMoment11.Jacobi (primitive primitive_monomial)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

theorem norm_decode_power (z : ℝ) (P0 : OldPoles z) (i : Fin 6) :
    normD z *ᵥ (normC z)^(i.val) = Pi.single i 1 := by
  fin_cases i
  · exact norm_decode_power0 z P0
  · exact norm_decode_power1 z P0
  · exact norm_decode_power2 z P0
  · exact norm_decode_power3 z P0
  · exact norm_decode_power4 z P0
  · exact norm_decode_power5 z P0

#print axioms norm_decode_power

end
end RKResearch.Certified.Graded.DIRK13Old
