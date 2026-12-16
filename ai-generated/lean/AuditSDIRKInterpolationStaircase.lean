module

import RKCert.ReviewedNative.SDIRKInterpolationLayer
import Mathlib.Data.ZMod.Basic

open RKResearch RKResearch.Certified.SDIRKInterpolationLayer
open scoped Matrix

#check @cardinalTable_eval
#check @cardinalRead_moment
#check @append_pure_layer
#check @exists_exactOrder
#print axioms cardinalTable_eval
#print axioms append_pure_layer
#print axioms exists_exactOrder

-- A square-zero nonzero element cannot be a unit.
example : ¬ IsUnit (5 : ZMod 25) := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_right_inv
  have sq : (5 : ZMod 25) * 5 = 0 := by decide
  have hz : (5 : ZMod 25) = 0 := by
    calc
      (5 : ZMod 25) = 5 * (5 * v) := by rw [hv, mul_one]
      _ = 0 := by rw [← mul_assoc, sq, zero_mul]
  exact (by decide : (5 : ZMod 25) ≠ 0) hz

example : ∃ (A : Matrix (Fin 11) (Fin 11) (ZMod 25)) (b : Fin 11 → ZMod 25),
    (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = 5) ∧
    HasOrder 4 A b ∧ ¬ HasOrder 5 A b := by
  let _ : Fact (1 < 25) := ⟨by decide⟩
  exact exists_exactOrder (p := 4) (by decide)
    (IsUnit.of_mul_eq_one (24 : ZMod 25) (by decide)) 5

-- The unpaid next size is zero in this coefficient field.
example : ∃ (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (b : Fin 2 → ZMod 2),
    (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = 1) ∧
    HasOrder 1 A b ∧ ¬ HasOrder 2 A b :=
  exists_exactOrder (p := 1) (by decide)
    (IsUnit.of_mul_eq_one (1 : ZMod 2) (by decide)) 1
