module

public import AuditSDIRK8CenterASquare
public import AuditSDIRK8CenterAPair
public import AuditSDIRK8CenterATriple
public import AuditSDIRK8CenterMSquare
public import AuditSDIRK8CenterMPair
public import AuditSDIRK8CenterMTriple

import Mathlib.Tactic.Ring

@[expose] public section

/-! Join the checked factors incident to the two nonfixed head clocks.
This is a scalar readout: no joined residue or complete product is checked. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenteredHeadJoin

open IntegerPolyRootReplay
open IntegerGuard (D)

theorem joined_subgroup_on_actual_clocks {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (a m z : K)
    (ha : eval IntegerGuard.ad y = (D : K)*a)
    (hm : eval IntegerGuard.md y = (D : K)*m)
    (hz : eval IntegerGuard.zd y = (D : K)*z) :
    (eval CenterAProduct.threeDifferences.2 y * eval CenterMProduct.threeDifferences.2 y) *
      (eval CenterAProduct.squareA.2 y - eval CenterMProduct.squareM.2 y) =
    (64*(D : K)^6*(1-a)*(1+a-z)*(4-a)*(4+a-z)*(7-a)*(7+a-z)) *
    (64*(D : K)^6*(1-m)*(1+m-z)*(4-m)*(4+m-z)*(7-m)*(7+m-z)) *
    (4*(D : K)^2*(a-m)*(a+m-z)) := by
  have ea := CenterAProduct.subgroup_on_actual_clocks root CenterAProduct.squareChecked
    CenterAProduct.twoChecked CenterAProduct.threeChecked a z ha hz
  have em := CenterMProduct.subgroup_on_actual_clocks root CenterMProduct.squareChecked
    CenterMProduct.twoChecked CenterMProduct.threeChecked m z hm hz
  have esA := CenterAProduct.eval_checked root CenterAProduct.squareChecked
  have esM := CenterAProduct.eval_checked root CenterMProduct.squareChecked
  have ed : eval CenterAProduct.squareA.2 y - eval CenterMProduct.squareM.2 y =
      4*(D : K)^2*(a-m)*(a+m-z) := by
    calc
      _ = eval CenterAProduct.centerA y * eval CenterAProduct.centerA y -
          eval CenterMProduct.centerM y * eval CenterMProduct.centerM y :=
        congrArg₂ (· - ·) esA esM
      _ = _ := by
        simp only [CenterAProduct.centerA, CenterMProduct.centerM, eval_sub, eval_scale,
          Int.cast_ofNat, ha, hm, hz]
        ring
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) ea em) ed

end RKResearch.Certified.SDIRK8ACWordWitness.CenteredHeadJoin
