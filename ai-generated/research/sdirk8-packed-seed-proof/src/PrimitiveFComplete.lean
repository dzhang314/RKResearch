module

public import PrimitiveFBand0
public import PrimitiveFBand1
public import PrimitiveFBand2
public import PrimitiveFBand3
public import PrimitiveFBand4
public import PrimitiveFGrid0
public import PrimitiveFGrid1
public import PrimitiveFGrid2
public import PrimitiveFGrid3
public import PrimitiveFGrid4

import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF

open IntegerPolyRootReplay IntegerPolyRootReplay.GridObservation
open IntegerPolyRootReplay.ScaledResidueChain

private def grid : List Int :=
  ((List.range 11).map (fun j => (-27)+(Int.ofNat j))) ++
    ((List.range 11).map (fun j => (-16)+(Int.ofNat j))) ++
    ((List.range 11).map (fun j => (-5)+(Int.ofNat j))) ++
    ((List.range 11).map (fun j => 6+(Int.ofNat j))) ++
    ((List.range 11).map (fun j => 17+(Int.ofNat j)))

private theorem grid_nodup : grid.Nodup := by decide +kernel

private theorem grid_budget :
    budget Data.left.residue Data.right.residue P Data.finalQuotient PrimitiveEAttachment.Data.f0 ≤
      grid.length := by decide +kernel

theorem eval_final_product {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    eval Data.left.residue y * eval Data.right.residue y =
      (Data.finalLocal : K) * eval PrimitiveEAttachment.Data.f0 y := by
  apply eval_scaled_product_at_root root grid_nodup grid_budget
  simp only [grid, checkScaled_append, final_block_0_checked, final_block_1_checked,
    final_block_2_checked, final_block_3_checked, final_block_4_checked]
  rfl

theorem eval_final_row {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    eval (scale finalContent PrimitiveEAttachment.Data.f0) y =
      leftRow.out.read y * rightRow.out.read y := by
  have hf : eval leftRow.out.residue y * eval rightRow.out.residue y =
      (Data.finalLocal : K) * eval PrimitiveEAttachment.Data.f0 y := eval_final_product root
  calc
    _ = (leftRow.out.content : K)*(rightRow.out.content : K)*
      ((Data.finalLocal : K)*eval PrimitiveEAttachment.Data.f0 y) := by
        simp only [finalContent, eval_scale, Int.cast_mul, mul_assoc]
    _ = _ := by
      rw [← hf]
      simp only [Value.read, eval_scale]
      ring

/-- Product of the five normalized moment reads and the two raw
integer scalar factors. The external d^40 scale is not part of this tree. -/
theorem eval_primitiveF_checked {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    eval (scale finalContent PrimitiveEAttachment.Data.f0) y =
      q0.read y * q1.read y * q2.read y * q3.read y * q4.read y *
        ellValue.read y * deltaValue.read y := by
  rw [eval_final_row root, eval_product_row root left_checked, eval_product_row root right_checked,
    eval_product_row root q3Delta_checked, eval_product_row root q1Ell_checked,
    eval_product_row root q2Q4_checked]
  ac_rfl

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF
