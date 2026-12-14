module

public import AuditCenterDet
public import AuditSDIRK8DecoderPivot
public import RKCert.ReviewedNative.SDIRK8CenterGaps
import all AuditCubicReadoutsJoin
import all AuditSDIRK8LegacyL
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! The six integer arrays already checked by the determinant gate are
the three model gaps with their common 5040·13⁷ scale and respective
powers of the existing clock denominator. No selector root is needed. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterRank

open IntegerPolyRootReplay
open IntegerPolyRootReplay.RationalResidue (qEval)
open SDIRK8WordPackets (gapFF gapFG gapGG)

variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private theorem interval_read (y : K) : qEval ConstructorInternal.z y = y/13 := by
  change ((0 : ℚ) : K) + y*qEval [1/13] y = y/13
  rw [Rat.cast_zero, zero_add, ConstructorInternal.eval_rat_singleton, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat]
  ring

theorem read_scaled_a (y : K) :
    Packing.read y CubicCoeffGate.a = (IntegerGuard.D : K) * qEval aSeed y :=
  (CubicCoeffGate.read_a y).trans (LegacyRead.legacy_a_scale y)

private theorem scaled_FG (y d a : K) :
    d*eval fg0 y + d*a*eval fg1 y = d*(5040*13^7)*gapFG (y/13) a := by
  norm_num [fg0, fg1, eval, gapFG]; ring

private theorem scaled_GG (y d a : K) :
    d^2*eval gg0 y + d*a*(d*eval gg1 y + d*a*eval gg2 y) =
      d^2*(5040*13^7)*gapGG (y/13) a := by
  norm_num [gg0, gg1, gg2, eval, gapGG]; ring

theorem read_A (y : K) :
    Packing.read y A = (5040*13^7)*gapFF (qEval ConstructorInternal.z y) := by
  rw [A, Packing.read, interval_read]
  norm_num [ff, eval, gapFF]; ring

theorem read_B (y : K) :
    Packing.read y B = (IntegerGuard.D : K)*(5040*13^7)*
      gapFG (qEval ConstructorInternal.z y) (qEval aSeed y) := by
  simp only [B, Packing.read, read_scaled_a, CubicCoeffGate.D_read, interval_read]
  exact scaled_FG _ _ _

theorem read_C (y : K) :
    Packing.read y C = (IntegerGuard.D : K)^2*(5040*13^7)*
      gapGG (qEval ConstructorInternal.z y) (qEval aSeed y) := by
  simp only [C, Packing.read, Int.cast_pow, read_scaled_a, CubicCoeffGate.D_read, interval_read]
  exact scaled_GG _ _ _

end RKResearch.Certified.SDIRK8ACWordWitness.CenterRank
