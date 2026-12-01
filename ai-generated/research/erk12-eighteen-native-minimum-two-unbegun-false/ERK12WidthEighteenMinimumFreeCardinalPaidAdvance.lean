module
public import ERK12WidthEighteenMinimumNormalizedScalarTransition

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- Each unbegun common axis pays its genuine anchored cardinal
with zero input numerator. There is no unearned free variable at
an opened or completed fixed label. -/
theorem actual_minimum_free_cardinal_paid_advance (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {i o : Fin 18} (i12 : i.val≤12) (o12 : o.val≤12)
    (step : o.val ≤ i.val+1)
    {a : ℝ} (free : a∈P.shared \ minimumLiteralOpeningLabels M P.shared i.val) :
    ∃ K : ℝ[X],K.natDegree+P.shared.card≤7 ∧
      (∀ x∈minimumLiteralResidualLabels M P.shared o.val,K.eval x=0) ∧
      ∀ x∈P.grid,x∉P.shared \ minimumLiteralOpeningLabels M P.shared o.val →
        (primitive (cardinalInput a)).eval x=minimumCommonCalibratedWeight P x*K.eval x := by
  have debt := P.totalDegree.trans_le qDegree
  have bound : (0:ℝ[X]).natDegree+P.shared.card≤6 := by rw [natDegree_zero]; omega
  have ar := ((P.sharedRoots a).mp (Finset.mem_sdiff.mp free).1).1
  refine actual_minimum_normalized_paid_advance P strict last prot Head w4 flags zeroLoud qDegree
    i12 o12 step (cardinalInput a) 0 (cardinal_input_degree a) (cardinal_input_anchored a) bound
    (fun _ _=>eval_zero) ?_
  intro x xm active
  have apart : x≠a := fun h=>active (h.symm ▸ free)
  rw [cardinal_input_other_zero a x apart ar ((P.roots x).mp xm),eval_zero,mul_zero]

/-- Advancing a free cardinal into more actual residual roots than
its allowed normalized degree is impossible. The primitive is
tested at a true fixed label outside the whole shared set. -/
theorem actual_minimum_free_cardinal_overpaid_false (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {i o : Fin 18} (i12 : i.val≤12) (o12 : o.val≤12)
    (step : o.val ≤ i.val+1)
    {a : ℝ} (free : a∈P.shared \ minimumLiteralOpeningLabels M P.shared i.val)
    (over : 7<(minimumLiteralResidualLabels M P.shared o.val).card+P.shared.card) :
    False := by
  obtain ⟨K,Kd,van,read⟩ := actual_minimum_free_cardinal_paid_advance P strict last prot
    Head w4 flags zeroLoud qDegree i12 o12 step free
  let B := minimumLiteralResidualLabels M P.shared o.val
  have K0 : K=0 := by
    by_contra nonzero
    have d : K.degree < (B.card:WithBot ℕ) := by
      rw [degree_eq_natDegree nonzero]
      exact WithBot.coe_lt_coe.mpr (show K.natDegree<B.card by
        change 7<B.card+P.shared.card at over
        omega)
    exact nonzero (eq_zero_of_degree_lt_of_eval_finset_eq_zero B d van)
  have room : P.shared.card < P.grid.card := by
    have debt := P.totalDegree.trans_le qDegree
    rw [P.five]
    omega
  obtain ⟨x,xm,no⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  have readx := read x xm (fun h=>no (Finset.mem_sdiff.mp h).1)
  rw [K0,eval_zero,mul_zero] at readx
  exact cardinal_input_primitive_nonzero a x ((P.sharedRoots a).mp (Finset.mem_sdiff.mp free).1).1
    ((P.roots x).mp xm) readx

#print axioms actual_minimum_free_cardinal_paid_advance
#print axioms actual_minimum_free_cardinal_overpaid_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
