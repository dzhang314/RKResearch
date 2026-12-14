module

public import AuditSDIRK8PrimitiveFLeaves
public import AuditSDIRK8LegacyL
import all AuditSDIRK8LegacyL
import Mathlib.Tactic.Ring

@[expose] public section

/-! One actual new product for the condensed SDIRK8 proof. The primitive
ell and delta lists are already authenticated. No cubic, mixed moment,
rank equation, or real selector is checked in this leaf. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CondensedK

open IntegerPolyRootReplay
open IntegerPolyRootReplay.PackedResidueProduct
open IntegerPolyRootReplay.ScaledResidueChain (Value)
open IntegerPolyRootReplay.RationalResidue (qEval)

def width : Nat := 1248
def negDelta : ZP := scale (-1) PrimitiveF.deltaValue.residue
def candidate : ZP × ZP :=
  candidates width 28 P PrimitiveF.ellValue.residue negDelta

set_option exponentiation.threshold 1248 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem packed_checked :
    packedEq width P PrimitiveF.ellValue.residue negDelta candidate.1 candidate.2 := by
  unfold packedEq
  decide +kernel

set_option exponentiation.threshold 1248 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cost_checked :
    coefficientCost P PrimitiveF.ellValue.residue negDelta candidate.1 candidate.2 < 2^width := by
  decide +kernel

def clearedK : Value :=
  ⟨PrimitiveF.ellValue.content * PrimitiveF.deltaValue.content, candidate.2⟩

private theorem scale_negative_product {K : Type*} [CommRing K] (a b x y : K) :
    (a*b)*(x*(-y)) = (a*x)*(-(b*y)) := by ring

theorem eval_clearedK_product {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) :
    clearedK.read y = PrimitiveF.ellValue.read y * (-PrimitiveF.deltaValue.read y) := by
  have h := remainder_sound root packed_checked cost_checked
  simp only [clearedK, Value.read, eval_scale, Int.cast_mul, h, negDelta,
    Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  exact scale_negative_product _ _ _ _

private theorem scale_K {K : Type*} [CommRing K] (d a e : K) :
    (6*d*e)*(-(-54*((d*a-d)*(d*a-4*d)*(d*a-7*d)))) =
      324*d^4*(e*((a-1)*(a-4)*(a-7))) := by ring

/-- 324 D^4 times the literal K of the condensed checker. The integer
transport cancels this scale only in its downstream field comparison. -/
theorem eval_clearedK {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    clearedK.read y = 324*(IntegerGuard.D : K)^4*(qEval ConstructorInternal.ell y *
      ((qEval aSeed y-1)*(qEval aSeed y-4)*(qEval aSeed y-7))) := by
  have he := PrimitiveF.eval_ellValue y
  have hd := PrimitiveF.eval_deltaValue_factored root
  have hescale := (LegacyRead.eval_legacy_ell_delta_scaled root).1
  have ha := LegacyRead.legacy_a_scale y
  rw [eval_clearedK_product root, he, hd, hescale, ha]
  exact scale_K _ _ _

end RKResearch.Certified.SDIRK8ACWordWitness.CondensedK
