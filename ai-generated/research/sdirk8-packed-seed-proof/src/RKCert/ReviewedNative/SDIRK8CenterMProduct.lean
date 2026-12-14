module

public import RKCert.ReviewedNative.SDIRK8CenterAProduct

import Mathlib.Tactic.Ring

@[expose] public section

/-! The second three-factor reflected-head subgroup. Reuse the fixed
clock squares and proof rule from the verified A-center packet. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterMProduct

open IntegerPolyRootReplay
open IntegerPolyRootReplay.PackedResidueProduct (candidates)
open CenterAProduct (fixedCenter fixedSquare Checked eval_checked)

def centerM : ZP := sub (scale 2 IntegerGuard.md) IntegerGuard.zd

def squareM : ZP × ZP := candidates 1536 28 P centerM centerM

def difference (k : Nat) : ZP := sub (fixedSquare k) squareM.2

def twoDifferences : ZP × ZP := candidates 3072 28 P (difference 1) (difference 4)

def threeDifferences : ZP × ZP :=
  candidates 4608 28 P twoDifferences.2 (difference 7)

open IntegerGuard (D)

theorem subgroup_on_actual_clocks {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0)
    (hs : Checked 1536 centerM centerM squareM)
    (hp : Checked 3072 (difference 1) (difference 4) twoDifferences)
    (ht : Checked 4608 twoDifferences.2 (difference 7) threeDifferences)
    (m z : K) (hm : eval IntegerGuard.md y = (D : K)*m)
    (hz : eval IntegerGuard.zd y = (D : K)*z) :
    eval threeDifferences.2 y =
      64*(D : K)^6*(1-m)*(1+m-z)*(4-m)*(4+m-z)*(7-m)*(7+m-z) := by
  have hg (k : Nat) :
      eval (difference k) y = 4*(D : K)^2*((k : K)-m)*((k : K)+m-z) := by
    rw [difference, eval_sub, fixedSquare, eval_mul, eval_checked root hs]
    simp only [fixedCenter, centerM, eval_sub, eval_scale, eval, Int.ofNat_eq_natCast,
      Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
      mul_zero, add_zero, hm, hz]
    ring
  rw [eval_checked root ht, eval_checked root hp]
  simp only [hg, Nat.cast_one, Nat.cast_ofNat]
  ring

end RKResearch.Certified.SDIRK8ACWordWitness.CenterMProduct
