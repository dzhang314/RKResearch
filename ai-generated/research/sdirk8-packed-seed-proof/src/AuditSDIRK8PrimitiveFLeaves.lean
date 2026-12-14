module

public import AuditSDIRK8PrimitiveFMultiplication
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessIntegerGuard
public import RKCert.ReviewedNative.PackedExprObservation

import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

def deltaExpr : Packing.Expr :=
  let x : Packing.Expr := .atom Data.centerResidue
  .plus (.coeff Data.deltaCubic (.times (.times x x) x)) (.coeff Data.deltaLinear x)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem ell_checked :
    scale ellValue.content ellValue.residue = IntegerGuard.ellNum := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem delta_center_checked :
    scale Data.centerContent Data.centerResidue =
      sub IntegerGuard.ad [Int.ofNat (4*IntegerGuard.D)] := by
  decide +kernel

theorem delta_coeffs_checked :
    Data.deltaCommon*Data.deltaCubic = -54*Data.centerContent^3 ∧
    Data.deltaCommon*Data.deltaLinear =
      486*(Int.ofNat IntegerGuard.D)^2*Data.centerContent := by decide +kernel

set_option exponentiation.threshold 1664 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem delta_checked :
    PackedExprObservation.check 1664 P deltaExpr Data.deltaObs.quotient
      Data.deltaObs.residue Data.deltaObs.localScale := by
  unfold PackedExprObservation.check
  decide +kernel

theorem eval_ellValue {K : Type*} [CommRing K] (y : K) :
    ellValue.read y = eval IntegerGuard.ellNum y :=
  congrArg (fun p : ZP => eval p y) ell_checked

/-- Only the primitive factor reduction. Identify this cubic with the
old deltaNum using the already checked LegacyRead.eval_deltaNum_factored. -/
theorem eval_deltaValue_factored {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) :
    deltaValue.read y =
      -54*((eval IntegerGuard.ad y-(IntegerGuard.D : K))*
        (eval IntegerGuard.ad y-4*(IntegerGuard.D : K))*
        (eval IntegerGuard.ad y-7*(IntegerGuard.D : K))) := by
  let x := eval Data.centerResidue y
  let s := (Data.centerContent : K)
  let d := (IntegerGuard.D : K)
  have hp : (Data.deltaCubic : K)*(x*x*x)+(Data.deltaLinear : K)*x =
      (Data.deltaObs.localScale : K)*eval Data.deltaObs.residue y :=
    PackedExprObservation.eval_at_root root delta_checked
  have hx : s*x = eval IntegerGuard.ad y-4*d := by
    have hh := congrArg (fun p : ZP => eval p y) delta_center_checked
    rw [eval_scale, eval_sub] at hh
    have hc : eval [Int.ofNat (4*IntegerGuard.D)] y = 4*d := by
      simp only [eval, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_zero, add_zero, d]
      push_cast
      norm_num
    rw [hc] at hh
    exact hh
  have h3 : (Data.deltaCommon : K)*(Data.deltaCubic : K) = (-54 : K)*s^3 := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, s] using
      congrArg (fun z : Int => (z : K)) delta_coeffs_checked.1
  have h1 : (Data.deltaCommon : K)*(Data.deltaLinear : K) = 486*d^2*s := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.ofNat_eq_natCast, Int.cast_natCast,
      Int.cast_ofNat, d, s] using congrArg (fun z : Int => (z : K)) delta_coeffs_checked.2
  calc
    _ = (Data.deltaCommon : K) *
        ((Data.deltaObs.localScale : K)*eval Data.deltaObs.residue y) := by
      simp only [deltaValue, Value.read, eval_scale, Int.cast_mul, mul_assoc]
    _ = ((Data.deltaCommon : K)*(Data.deltaCubic : K))*(x*x*x) +
        ((Data.deltaCommon : K)*(Data.deltaLinear : K))*x := by rw [← hp]; ring
    _ = -54*(s*x)^3 + 486*d^2*(s*x) := by rw [h3, h1]; ring
    _ = _ := by rw [hx]; dsimp only [d]; ring

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF
