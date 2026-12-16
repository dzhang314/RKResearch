module

public import RKCert.ReviewedNative.PaidRingMomentDecoder
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open scoped Matrix
open RKResearch.Certified

#check @ResidueMatrixSplit.exists_leftInverse_of_residue_splits
#check @ResidueMatrixSplit.exists_leftInverse_of_residue_injective
#check @PaidRingMomentDecoder.mul_factorialReciprocal
#check @PaidRingMomentDecoder.actualBank_column
#check @PaidRingMomentDecoder.exists_decoder_of_residue_bank
#check @PaidRingMomentDecoder.scalarBank_map_field
#print axioms ResidueMatrixSplit.exists_leftInverse_of_residue_splits
#print axioms ResidueMatrixSplit.exists_leftInverse_of_residue_injective
#print axioms PaidRingMomentDecoder.mul_factorialReciprocal
#print axioms PaidRingMomentDecoder.actualBank_column
#print axioms PaidRingMomentDecoder.exists_decoder_of_residue_bank
#print axioms PaidRingMomentDecoder.scalarBank_map_field

/-- The two one-row minors 2 and 3 are both nonunits. The residue
criterion still gives a single integer left inverse. -/
example : ∃ M : Matrix (Fin 2) (Fin 1) ℤ,
    (∀ i, ¬IsUnit (M i 0)) ∧ ∃ L : Matrix (Fin 1) (Fin 2) ℤ, L*M=1 := by
  let M : Matrix (Fin 2) (Fin 1) ℤ := fun i _ => if i=0 then 2 else 3
  refine ⟨M,?_,ResidueMatrixSplit.exists_leftInverse_of_residue_injective M ?_⟩
  · intro i bad
    have signs := Int.isUnit_eq_one_or bad
    fin_cases i <;> norm_num [M] at signs
  · intro I _ u v same
    have z0 := congrFun same (0 : Fin 2)
    have z1 := congrFun same (1 : Fin 2)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_unique] at z0 z1
    change Ideal.Quotient.mk I (M 0 0)*u 0=Ideal.Quotient.mk I (M 0 0)*v 0 at z0
    change Ideal.Quotient.mk I (M 1 0)*u 0=Ideal.Quotient.mk I (M 1 0)*v 0 at z1
    have r0 : (2 : ℤ ⧸ I)*u 0=(2 : ℤ ⧸ I)*v 0 := by
      simpa only [M,ite_true,map_ofNat] using z0
    have r1 : (3 : ℤ ⧸ I)*u 0=(3 : ℤ ⧸ I)*v 0 := by
      simpa only [M,ite_eq_right (show (1 : Fin 2)≠0 by decide),map_ofNat] using z1
    funext i
    rw [Fin.eq_zero i]
    calc
      u 0 = (3 : ℤ ⧸ I)*u 0-(2 : ℤ ⧸ I)*u 0 := by ring
      _ = (3 : ℤ ⧸ I)*v 0-(2 : ℤ ⧸ I)*v 0 := by rw [r1,r0]
      _ = v 0 := by ring
