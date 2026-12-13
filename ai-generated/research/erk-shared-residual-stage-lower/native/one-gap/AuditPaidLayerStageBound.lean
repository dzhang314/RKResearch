module

public import RKPaidLayerStageBound
public import Mathlib.Algebra.Field.Defs

@[expose] public section

open RKResearch RKResearch.Certified.Graded.ForwardPaid
open RKResearch.Certified.Graded.Chronological

#check order_two_mul_sub_five_add_layer_extra_le_stages_field
#check order_two_mul_sub_five_add_layer_extra_le_stages_ring
#print axioms order_two_mul_sub_five_add_layer_extra_le_stages_field
#print axioms order_two_mul_sub_five_add_layer_extra_le_stages_ring

#check order_two_mul_sub_five_add_gap_layer_extra_le_stages_field
#check order_two_mul_sub_five_add_gap_layer_extra_le_stages_ring
#print axioms order_two_mul_sub_five_add_gap_layer_extra_le_stages_field
#print axioms order_two_mul_sub_five_add_gap_layer_extra_le_stages_ring

section FieldChecks
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
variable (strict : ∀ i j, i ≤ j → A i j = 0)
include strict

theorem audit_paid_layer_stage_field14 (ho : HasOrder 14 A b) : 23 ≤ s := by
  have h := order_two_mul_sub_five_add_layer_extra_le_stages_field strict ho (by decide)
  rwa [show 2*14-5+totalLayerExtra 14 = 23 by decide] at h

theorem audit_paid_layer_stage_field70 (ho : HasOrder 70 A b) : 137 ≤ s := by
  have h := order_two_mul_sub_five_add_layer_extra_le_stages_field strict ho (by decide)
  rwa [show 2*70-5+totalLayerExtra 70 = 137 by decide] at h

set_option maxRecDepth 4096 in
theorem audit_paid_layer_stage_field256 (ho : HasOrder 256 A b) : 887 ≤ s := by
  have h := order_two_mul_sub_five_add_layer_extra_le_stages_field strict ho (by decide)
  rwa [show 2*256-5+totalLayerExtra 256 = 887 by decide] at h

theorem audit_paid_gap_stage_field60 (ho : HasOrder 60 A b) : 117 ≤ s := by
  have h := order_two_mul_sub_five_add_gap_layer_extra_le_stages_field strict ho (by decide)
  rwa [show 2*60-5+gapTotalLayerExtra 60 = 117 by decide] at h

theorem audit_paid_gap_stage_field70 (ho : HasOrder 70 A b) : 147 ≤ s := by
  have h := order_two_mul_sub_five_add_gap_layer_extra_le_stages_field strict ho (by decide)
  rwa [show 2*70-5+gapTotalLayerExtra 70 = 147 by decide] at h

set_option maxRecDepth 4096 in
theorem audit_paid_gap_stage_field256 (ho : HasOrder 256 A b) : 929 ≤ s := by
  have h := order_two_mul_sub_five_add_gap_layer_extra_le_stages_field strict ho (by decide)
  rwa [show 2*256-5+gapTotalLayerExtra 256 = 929 by decide] at h

end FieldChecks

section RingChecks
variable {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
variable (strict : ∀ i j, i ≤ j → A i j = 0)
include strict

theorem audit_paid_layer_stage_ring14 (ho : HasOrder 14 A b) : 23 ≤ s := by
  have h := order_two_mul_sub_five_add_layer_extra_le_stages_ring strict ho (by decide)
  rwa [show 2*14-5+totalLayerExtra 14 = 23 by decide] at h

theorem audit_paid_layer_stage_ring70 (ho : HasOrder 70 A b) : 137 ≤ s := by
  have h := order_two_mul_sub_five_add_layer_extra_le_stages_ring strict ho (by decide)
  rwa [show 2*70-5+totalLayerExtra 70 = 137 by decide] at h

set_option maxRecDepth 4096 in
theorem audit_paid_layer_stage_ring256 (ho : HasOrder 256 A b) : 887 ≤ s := by
  have h := order_two_mul_sub_five_add_layer_extra_le_stages_ring strict ho (by decide)
  rwa [show 2*256-5+totalLayerExtra 256 = 887 by decide] at h

theorem audit_paid_gap_stage_ring60 (ho : HasOrder 60 A b) : 117 ≤ s := by
  have h := order_two_mul_sub_five_add_gap_layer_extra_le_stages_ring strict ho (by decide)
  rwa [show 2*60-5+gapTotalLayerExtra 60 = 117 by decide] at h

theorem audit_paid_gap_stage_ring70 (ho : HasOrder 70 A b) : 147 ≤ s := by
  have h := order_two_mul_sub_five_add_gap_layer_extra_le_stages_ring strict ho (by decide)
  rwa [show 2*70-5+gapTotalLayerExtra 70 = 147 by decide] at h

set_option maxRecDepth 4096 in
theorem audit_paid_gap_stage_ring256 (ho : HasOrder 256 A b) : 929 ≤ s := by
  have h := order_two_mul_sub_five_add_gap_layer_extra_le_stages_ring strict ho (by decide)
  rwa [show 2*256-5+gapTotalLayerExtra 256 = 929 by decide] at h

end RingChecks

#print axioms audit_paid_layer_stage_field256
#print axioms audit_paid_layer_stage_ring256

#print axioms audit_paid_gap_stage_field256
#print axioms audit_paid_gap_stage_ring256
