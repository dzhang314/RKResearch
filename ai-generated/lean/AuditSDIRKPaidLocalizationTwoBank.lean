module

public import RKCert.ReviewedNative.PaidLocalizationTwoBank
import RKCert.ReviewedNative.MatrixRowCompletion
import Mathlib.Data.ZMod.Basic

public section

open scoped Matrix
open RKResearch.Certified

#check @MatrixRowCompletion.exists_mulVec_injective_completion
#check @PaidRingMomentDecoder.exists_paid_grid_bank_completion
#check @PaidRingMomentDecoder.scalarBank_map_paid
#check @PaidRingMomentDecoder.exists_residue_injective_two_bank
#check @PaidRingMomentDecoder.finite_ideals_containing_localized_nonzero
#check @PaidRingMomentDecoder.factorialLocalization_paid
#check @PaidRingMomentDecoder.factorialLocalization_toPaid
#check @PaidRingMomentDecoder.exists_factorialLocalization_two_bank
#check @PaidRingMomentDecoder.exists_paid_two_bank_leftInverse
#check @PaidRingMomentDecoder.exists_paid_two_bank_decoder_plan
#print axioms MatrixRowCompletion.exists_mulVec_injective_completion
#print axioms PaidRingMomentDecoder.exists_paid_grid_bank_completion
#print axioms PaidRingMomentDecoder.scalarBank_map_paid
#print axioms PaidRingMomentDecoder.exists_residue_injective_two_bank
#print axioms PaidRingMomentDecoder.finite_ideals_containing_localized_nonzero
#print axioms PaidRingMomentDecoder.factorialLocalization_paid
#print axioms PaidRingMomentDecoder.factorialLocalization_toPaid
#print axioms PaidRingMomentDecoder.exists_factorialLocalization_two_bank
#print axioms PaidRingMomentDecoder.exists_paid_two_bank_leftInverse
#print axioms PaidRingMomentDecoder.exists_paid_two_bank_decoder_plan

private theorem testPaid : IsUnit (Nat.factorial 4 : ZMod 25) := by
  rw [show (Nat.factorial 4 : ZMod 25) = -1 by decide]
  exact isUnit_one.neg

/-- Exercise the left-inverse theorem in a paid ring with a nonzero
nilpotent, rather than only in a field. -/
example : ∃ clock : Fin 1 ⊕ Fin 1 → ZMod 25,
    ∃ L : Matrix (Fin 3) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (ZMod 25),
      L * PaidRingMomentDecoder.scalarBank (p:=4) testPaid 2 2 clock = 1 :=
  PaidRingMomentDecoder.exists_paid_two_bank_leftInverse (p:=4) (q:=2) (r:=1) testPaid (by decide) (by decide)
