module

public import RKCert.ReviewedNative.PackedResidueProduct
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessIntegerGuard

import Mathlib.Tactic.Ring

@[expose] public section

/-! One three-factor subgroup of the reflected head determinant.
No m-square, total determinant, inverse, or word condition is computed. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterAProduct

open IntegerPolyRootReplay
open IntegerPolyRootReplay.PackedResidueProduct

def fixedCenter (k : Nat) : ZP :=
  sub [Int.ofNat (2 * k * IntegerGuard.D)] IntegerGuard.zd

def centerA : ZP := sub (scale 2 IntegerGuard.ad) IntegerGuard.zd

def fixedSquare (k : Nat) : ZP := mul (fixedCenter k) (fixedCenter k)

def squareA : ZP × ZP := candidates 1536 28 P centerA centerA

def difference (k : Nat) : ZP := sub (fixedSquare k) squareA.2

def twoDifferences : ZP × ZP := candidates 3072 28 P (difference 1) (difference 4)

def threeDifferences : ZP × ZP :=
  candidates 4608 28 P twoDifferences.2 (difference 7)

def Checked (w : Nat) (u v : ZP) (answer : ZP × ZP) : Prop :=
  packedEq w P u v answer.1 answer.2 ∧
    coefficientCost P u v answer.1 answer.2 < 2^w

section FieldRead

variable {K : Type*} [CommRing K] {y : K}

theorem eval_checked {w : Nat} {u v : ZP} {answer : ZP × ZP}
    (root : eval P y = 0) (ok : Checked w u v answer) :
    eval answer.2 y = eval u y * eval v y :=
  remainder_sound root ok.1 ok.2

theorem difference_read (root : eval P y = 0) (ok : Checked 1536 centerA centerA squareA)
    (k : Nat) :
    eval (difference k) y = (eval (fixedCenter k) y)^2 - (eval centerA y)^2 := by
  rw [difference, eval_sub, fixedSquare, eval_mul, eval_checked root ok]
  simp only [pow_two]

theorem subgroup_read (root : eval P y = 0)
    (hs : Checked 1536 centerA centerA squareA)
    (hp : Checked 3072 (difference 1) (difference 4) twoDifferences)
    (ht : Checked 4608 twoDifferences.2 (difference 7) threeDifferences) :
    eval threeDifferences.2 y =
      ((eval (fixedCenter 1) y)^2 - (eval centerA y)^2) *
      ((eval (fixedCenter 4) y)^2 - (eval centerA y)^2) *
      ((eval (fixedCenter 7) y)^2 - (eval centerA y)^2) := by
  rw [eval_checked root ht, eval_checked root hp]
  simp only [difference_read root hs]

open IntegerGuard (D)

theorem scaled_difference (a z : K)
    (ha : eval IntegerGuard.ad y = (D : K)*a)
    (hz : eval IntegerGuard.zd y = (D : K)*z) (k : Nat) :
    (eval (fixedCenter k) y)^2 - (eval centerA y)^2 =
      4*(D : K)^2*((k : K)-a)*((k : K)+a-z) := by
  simp only [fixedCenter, centerA, eval_sub, eval_scale, eval, Int.ofNat_eq_natCast,
    Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, mul_zero, add_zero,
    ha, hz]
  ring

theorem subgroup_on_actual_clocks (root : eval P y = 0)
    (hs : Checked 1536 centerA centerA squareA)
    (hp : Checked 3072 (difference 1) (difference 4) twoDifferences)
    (ht : Checked 4608 twoDifferences.2 (difference 7) threeDifferences)
    (a z : K) (ha : eval IntegerGuard.ad y = (D : K)*a)
    (hz : eval IntegerGuard.zd y = (D : K)*z) :
    eval threeDifferences.2 y =
      64*(D : K)^6*(1-a)*(1+a-z)*(4-a)*(4+a-z)*(7-a)*(7+a-z) := by
  rw [subgroup_read root hs hp ht]
  simp only [scaled_difference a z ha hz, Nat.cast_one, Nat.cast_ofNat]
  ring

end FieldRead
end RKResearch.Certified.SDIRK8ACWordWitness.CenterAProduct
