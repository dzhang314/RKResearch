module

public import RKCert.ReviewedNative.PaidLocalizedNewtonTail
import RKCert.ReviewedNative.SDIRKTwoBankProbeUpgrade
public import Mathlib.Data.ZMod.Basic

public section

open RKResearch
open RKResearch.Certified
open PaidRingMomentDecoder SDIRKInterpolationLayer SDIRKRetainedDecoder PaidLocalizedNewtonTail
open scoped Matrix

/-- The all-fresh terminal of the new weighted construction remains exact
when its cleared next-bush size 5 is a nonzero nilpotent. -/
theorem localizedTerminalFourMod25 : Nonempty (ExactTableau (ZMod 25) 4 11) := by
  let R := FactorialLocalization 4
  let _ : Nontrivial R := ⟨⟨0,1,fun h => zero_ne_one
    (by simpa only [map_zero,map_one] using congrArg (rationalMap 4) h)⟩⟩
  have pay2 : IsUnit (((2 : ℕ).factorial : ℕ) : R) :=
    isUnit_nat_of_factorial (factorialLocalization_paid 4) (by decide) (by decide)
  obtain ⟨A,b,lo,di,hold,exactOld⟩ := exists_exactOrder (R:=R) (p:=2) (by decide) pay2 1
  let T : ExactTableau R 2 4 :=
    ⟨A,b,(by intro i j hi; exact lo i j hi),di,hold,exactOld⟩
  obtain ⟨D,dec⟩ := exists_paid_hilbert_ringDecoder (q:=0) pay2 (by decide) hold
  have paid : IsUnit (((4 : ℕ).factorial : ℕ) : ZMod 25) :=
    IsUnit.of_mul_eq_one 24 (by decide)
  let _ : Nontrivial (ZMod 25) := ⟨⟨0,1,by decide⟩⟩
  exact localized_terminal (v:=4) (p:=4) (s:=4) paid (by decide) (by decide) T D dec

example : (5 : ZMod 25) ≠ 0 ∧ (5 : ZMod 25)^2=0 := by decide

#print axioms localizedTerminalFourMod25

open RKResearch.Certified.PaidLocalizedNewtonTail
#print axioms powerAdjoints_map_field
#print axioms exists_completion
#print axioms separated_moments_next
#print axioms Completion.toRaw
#print axioms folded_nextMoment
#print axioms localized_literalLift
#print axioms localized_liftProvider
#print axioms localized_terminal
