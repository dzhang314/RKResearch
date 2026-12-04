module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOnePhysicalFifthTapGrid
public import RKCert.ReviewedNative.SDIRK8ProjectiveOnePhysicalFifthTapArithmetic
import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.TapFifthOne
open Graded.VerticalSexticProjection.One IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial

set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem fifth_resultant_nonzero {K : Type*} [Field K] [CharZero K] (g v : K)
    (roots : ∀ i,Bivariate.value g v (forms i)=0) (d0 : IntegerPolyRootReplay.eval diagonal g=0) :
    Fifth.eliminated dataOne g v ≠ 0 := by
  let _ : Fact (Nat.Prime 1009) := ⟨by decide⟩
  have n := physical_ne_zero (S:=ZMod 1009) 1009 diagonal targetNumerator matchingMultiplier matchingQuotient
    matchingCorrection diagonal.dropLast 13237548286199430907720060496215524342923301372696366101299200000000000000000 formalNumerator (by decide) (by decide)
    (by decide) (by decide) exact_residue_link target_is_unit g d0
  obtain ⟨live,ratio⟩ := ratio_at_common_root g v roots d0
  have e : Packing.read g (.atom ratioSlope)*v = Packing.read g (.minus (.atom []) (.atom ratioIntercept)) := by
    change IntegerPolyRootReplay.eval ratioSlope g*v=0-IntegerPolyRootReplay.eval ratioIntercept g
    rw [zero_sub,mul_comm]; exact (eq_div_iff live).mp ratio
  have nz : Bivariate.value g v fifthResultantForm ≠ 0 := by
    intro z
    apply n
    unfold formalNumerator
    rw [numerator_read g v _ _ _ e,z,mul_zero]
  have c := GridCircuit.vanishes g v _ crosswalk_receipt
  change atPoint g v (Fifth.eliminatedCircuit dataOne) - Bivariate.value g v fifthResultantForm=0 at c
  rw [Fifth.eliminatedCircuit_read] at c
  exact (sub_eq_zero.mp c).symm ▸ nz

theorem model_gate_nonzero {K : Type*} [Field K] [CharZero K] (g v a x : K)
    (roots : ∀ i,Bivariate.value g v (forms i)=0) (d0 : IntegerPolyRootReplay.eval diagonal g=0)
    (fourth : FourthAbscissa dataOne g v a) (fifth : Fifth.den dataOne g v*x=Fifth.num dataOne g v) :
    Fifth.gateValue dataOne g v a x ≠ 0 :=
  Fifth.at_actual_clock dataOne g v a x fourth fifth (fifth_resultant_nonzero g v roots d0)

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.TapFifthOne
