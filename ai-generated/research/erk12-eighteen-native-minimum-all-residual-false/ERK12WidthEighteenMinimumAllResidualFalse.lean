module
public import ERK12WidthEighteenMinimumLiteralEventGeometry
public import ERK12WidthEighteenMinimumLiteralResidualShift
public import ERKNativeClockBlockSelectedEvents

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- Once all five fixed models have become literal residual events at
a budgeted cut, go back to the true last one. Its single surviving
anchored scalar cardinal is realizable, but its paid primitive would
have to vanish at that last model. No no-earlier-missing hypothesis. -/
theorem actual_minimum_all_residual_models_false (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {stop : Fin 18} (stop12 : stop.val≤12) :
    let B := minimumLiteralResidualLabels M P.shared
    (B stop.val).card+P.shared.card≤7 → P.grid⊆B stop.val → False := by
  dsimp only
  let J := P.shared
  let B := minimumLiteralResidualLabels M J
  let O := minimumLiteralOpeningLabels M J
  let V := commonResidualFeature J w P.z (minimumCoprimeNumeratorFeature Q w)
  let E := clockBlockEventSet (nodes A) U V
  intro budget all
  change (B stop.val).card+J.card≤7 at budget
  change P.grid⊆B stop.val at all
  have eventEq (n : ℕ) (h : n≤12) : E n=B n :=
    (actual_minimum_literal_clock_event_sets strict last prot w4 flags zeroLoud
      P.sharedRoots P.ties h).2
  have covered : P.grid⊆E stop.val := by rw [eventEq _ stop12]; exact all
  obtain ⟨i,o,os,step,aM,fresh,shape,lastMissing⟩ :=
    literal_last_selected_clock_event (c:=nodes A) (U:=U) (v:=V) (stop:=stop)
      (show 0<P.grid.card by rw [P.five]; decide) covered
  have ib : i.val≤o.val := by omega
  have ob : o.val≤stop.val := os
  have o12 : o.val≤12 := ob.trans stop12
  have i12 : i.val≤12 := ib.trans o12
  let a := nodes A i
  change a∈P.grid at aM
  change a∉E i.val at fresh
  change E o.val=insert a (E i.val) at shape
  change P.grid \ E i.val={a} at lastMissing
  rw [eventEq _ i12] at fresh lastMissing
  rw [eventEq _ o12,eventEq _ i12] at shape
  have lastIs (x : ℝ) (xm : x∈P.grid) (off : x∉B i.val) : x=a := by
    have m : x∈P.grid \ B i.val := Finset.mem_sdiff.mpr ⟨xm,off⟩
    rw [lastMissing,Finset.mem_singleton] at m
    exact m
  have inc : (B o.val).card=(B i.val).card+1 := by
    rw [shape,Finset.card_insert_of_notMem fresh]
  have mono := (actual_minimum_literal_event_sets_mono strict last prot w4 flags zeroLoud
    P.sharedRoots P.ties ob stop12).2
  have cap := Finset.card_le_card mono
  change (B o.val).card ≤ (B stop.val).card at cap
  have degree : (B i.val).card+J.card≤6 := by omega
  have seen : a∈B o.val := by rw [shape]; exact Finset.mem_insert_self _ _
  have ar := (P.roots a).mp aM
  have active : a∉J \ O o.val := by
    intro free
    exact actual_minimum_free_no_fixed_residual strict prot Head M marker gU rel flags J
      P.sharedRoots P.ties ⟨a,free⟩ ar seen
  let f := cardinalInput a
  let Z := minimumResidualWeight P i.val
  have za : Z a≠0 := (minimum_residual_weight_ne_iff P i.val aM).mpr fresh
  let N := finiteClockFactors (B i.val)*C (f.eval a/Z a)
  have nzEval (x : ℝ) (xb : x∈B i.val) : N.eval x=0 := by
    simp only [N,eval_mul,finite_clock_factors_eval_zero _ xb,zero_mul]
  have numDegree : N.natDegree+J.card≤6 := by
    have size := natDegree_mul_le (p:=finiteClockFactors (B i.val)) (q:=C (f.eval a/Z a))
    rw [finite_clock_factors_degree,natDegree_C,add_zero] at size
    change N.natDegree≤(B i.val).card at size
    omega
  have modelIn (x : ℝ) (xm : x∈P.grid) : f.eval x=minimumCommonCalibratedWeight P x*N.eval x := by
    by_cases own : x=a
    · subst x
      simp only [N,eval_mul,eval_C,←mul_assoc]
      change f.eval a=Z a*(f.eval a/Z a)
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ za]
    · have yes : x∈B i.val := not_not.mp (fun off=>own (lastIs x xm off))
      rw [nzEval x yes,mul_zero]
      exact cardinal_input_other_zero a x own ar ((P.roots x).mp xm)
  obtain ⟨K,_,zeros,read⟩ := actual_minimum_normalized_paid_advance P strict last prot Head w4
    flags zeroLoud qDegree i12 o12 step.le f N (cardinal_input_degree a) (cardinal_input_anchored a)
    numDegree nzEval (fun x xm _=> modelIn x xm)
  have test := read a aM active
  rw [zeros a seen,mul_zero] at test
  exact cardinal_input_primitive_nonzero a a ar ar test

#print axioms actual_minimum_all_residual_models_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
