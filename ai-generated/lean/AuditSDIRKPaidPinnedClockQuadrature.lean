module

import RKCert.ReviewedNative.PaidPinnedClockQuadrature
import RKCert.ReviewedNative.PaidSampleGramGate
import Mathlib.Algebra.Field.ZMod

open RKResearch.Certified.ParametricNodalMoments RKResearch.Certified.PaidPinnedClockQuadrature

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def finitePins (i : Fin 2) : ZMod 17 := -(2*(i.val : ZMod 17))

/-- An actual finite-field client of the paid Cauchy, coefficient,
box selection and cardinal-weight package. It includes the fresh
degree-five scalar witness with two fixed reflected pins. -/
private theorem zmod17_five_clock_rule :
    ∃ (x : Fin 3 → ZMod 17) (w : Fin 2 ⊕ Fin 3 → ZMod 17),
      Function.Injective (Sum.elim finitePins x) ∧ (∀ i, w i ≠ 0) ∧
      (∀ j : ℕ, j < 5 →
        (∑ i : Fin 2 ⊕ Fin 3, w i * Sum.elim finitePins x i ^ j) = 1 / ((j+1 : ℕ) : ZMod 17)) ∧
      (∑ i : Fin 2 ⊕ Fin 3, w i * Sum.elim finitePins x i ^ 5) ≠ 1 / 6 := by
  have distinct : Function.Injective finitePins := by decide
  have capacity : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by decide
  have paid : ((Fintype.card (Fin 2 ⊕ Fin 3)).factorial : ZMod 17) ≠ 0 := by decide
  have wide : 3 * Fintype.card (Fin 2 ⊕ Fin 3) + 1 <
      (Finset.univ : Finset (ZMod 17)).card := by decide
  obtain ⟨x,w,_,hi,hw,exactMom,miss⟩ :=
    exists_paid_pinned_quadrature_on_box finitePins distinct capacity paid Finset.univ wide
  refine ⟨x,w,hi,hw,?_,?_⟩
  · simpa only [Fintype.card_sum,Fintype.card_fin] using exactMom
  · have five : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
    rw [five] at miss
    exact miss

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private def jointPins (i : Fin 2) : ZMod 19 := -(2*(i.val : ZMod 19))

private def bank : Finset (Fin 3) := {0,1}

/-- Two actual sample clocks of the same finite-field quadrature
also pay a two-row mixed quotient Gram determinant. -/
private theorem zmod19_joint_quadrature_and_sample_gate :
    ∃ (x : Fin 3 → ZMod 19) (w : Fin 2 ⊕ Fin 3 → ZMod 19),
      Function.Injective (Sum.elim jointPins x) ∧ (∀ i, w i ≠ 0) ∧
      (∀ j : ℕ, j < 5 →
        (∑ i : Fin 2 ⊕ Fin 3, w i * Sum.elim jointPins x i ^ j) = 1 / ((j+1 : ℕ) : ZMod 19)) ∧
      (∑ i : Fin 2 ⊕ Fin 3, w i * Sum.elim jointPins x i ^ 5) ≠ 1 / 6 ∧
      IsUnit (sampleGram bank x 1).det := by
  have distinct : Function.Injective jointPins := by decide
  have capacity : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by decide
  have paid : ((Fintype.card (Fin 2 ⊕ Fin 3)).factorial : ZMod 19) ≠ 0 := by decide
  have gatePaid : (Nat.factorial 5 : ZMod 19) ≠ 0 := by decide
  let G : Unit → MvPolynomial (Fin 3) (ZMod 19) := fun _ => sampleGramGate bank 1
  have live (j : Unit) : G j ≠ 0 := sampleGramGate_ne_zero bank 1 (by decide) gatePaid
  have charge (i : Fin 3) : (∑ j : Unit, (G j).degreeOf i) ≤ 2 := by
    have h := sampleGramGate_degree_charge (K:=ZMod 19) bank 1 i
    have fill : (if i∈bank then 1+1 else 0) ≤ 2 := by split <;> decide
    simpa [G] using h.trans fill
  have wide : 3 * Fintype.card (Fin 2 ⊕ Fin 3) + 1 + 2 <
      (Finset.univ : Finset (ZMod 19)).card := by decide
  obtain ⟨x,w,_,gate,hi,hw,exactMom,miss⟩ :=
    exists_paid_pinned_quadrature_with_gates_on_box jointPins distinct capacity paid G live 2
      charge Finset.univ wide
  refine ⟨x,w,hi,hw,?_,?_,sampleGram_unit_at_gate bank x 1 (gate ())⟩
  · simpa only [Fintype.card_sum,Fintype.card_fin] using exactMom
  · have five : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
    rw [five] at miss
    exact miss

#check @exists_paid_shift_ne_zero
#check @paid_nodal_gate_live
#check @paidPinnedGate_live
#check @exists_paid_pinned_quadrature_on_box
#check @zmod17_five_clock_rule
#check @zmod19_joint_quadrature_and_sample_gate

#print axioms inverseIndexMass_X_pow
#print axioms paid_shiftedHilbert_kernel
#print axioms exists_paid_shift_ne_zero
#print axioms hullMoment_ne_zero_of_paid
#print axioms paid_nodal_gate_live
#print axioms paidPinnedGate_live
#print axioms exists_paid_pinned_quadrature_on_box
#print axioms sampleGramGate_ne_zero
#print axioms sampleGramGate_degree_charge
#print axioms exists_paid_pinned_quadrature_with_gates_on_box
#print axioms zmod17_five_clock_rule
#print axioms zmod19_joint_quadrature_and_sample_gate
