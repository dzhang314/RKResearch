module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalArithmetic
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalGrid
import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentOne
open Graded.VerticalSexticProjection.One IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial

set_option maxRecDepth 24576 in
set_option maxHeartbeats 6000000 in
theorem nodal_resultant_nonzero {K : Type*} [Field K] [CharZero K] (g v : K)
    (roots : ∀ i,Bivariate.value g v (forms i)=0) (d0 : IntegerPolyRootReplay.eval diagonal g=0) :
    Silent.eliminated dataOne g v (2*g)≠0:=by
  let _ : Fact (Nat.Prime 1009) := ⟨by decide⟩
  have n := physical_ne_zero (S:=ZMod 1009) 1009 diagonal targetNumerator matchingMultiplier matchingQuotient
    matchingCorrection diagonal.dropLast 13237548286199430907720060496215524342923301372696366101299200000000000000000 formalNumerator (by decide) (by decide)
    (by decide) (by decide) exact_residue_link target_is_unit g d0
  obtain ⟨live,ratio⟩ := ratio_at_common_root g v roots d0
  have e : Packing.read g (.atom ratioSlope)*v = Packing.read g (.minus (.atom []) (.atom ratioIntercept)) := by
    change IntegerPolyRootReplay.eval ratioSlope g*v=0-IntegerPolyRootReplay.eval ratioIntercept g
    rw [zero_sub,mul_comm]; exact (eq_div_iff live).mp ratio
  rw [←resultForm_read]
  intro bad
  apply n
  unfold formalNumerator
  rw [numerator_read g v _ _ _ e,bad,mul_zero]

theorem nodal_nonzero {K : Type*} [Field K] [CharZero K] (g v a : K)
    (roots : ∀ i,Bivariate.value g v (forms i)=0) (d0 : IntegerPolyRootReplay.eval diagonal g=0)
    (fourth : FourthAbscissa dataOne g v a) :
    AffineNodal.cleared (Silent.factors dataOne g v (2*g) a) 1≠0:=
  Silent.nonzero_at_fourth dataOne g v (2*g) a fourth (nodal_resultant_nonzero g v roots d0)

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentOne
