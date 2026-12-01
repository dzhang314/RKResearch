module
public import ERK12WidthEighteenQZeroLiteralFiveOpenings

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module RKCert.Endpoint
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The three actual one-row residual transitions starting from
a fifth-opening base with no initial nonmodel marks. Each
transition inserts the clock of its literal original row.
The intervals between transitions have exact unchanged event sets. -/
structure SharpRankTwoThreeEvents {w : Fin 18 → K} {cut : Fin 18} {M : Finset K}
    (T : SharpQZeroFiveOpenings A b w cut M 2) where
  i : Fin 18
  j : Fin 18
  u : Fin 18
  v : Fin 18
  s : Fin 18
  t : Fin 18
  base : T.base ≤ i
  middle : j ≤ u
  later : v ≤ s
  last : t ≤ cut
  firstStep : j.val=i.val+1
  nextStep : v.val=u.val+1
  lastStep : t.val=s.val+1
  none : sharpFixedOpeningEvents A b w M T.slope i=∅
  first : sharpFixedOpeningEvents A b w M T.slope j={nodes A i}
  beforeNext : sharpFixedOpeningEvents A b w M T.slope u={nodes A i}
  next : sharpFixedOpeningEvents A b w M T.slope v=insert (nodes A u) {nodes A i}
  beforeLast : sharpFixedOpeningEvents A b w M T.slope s=insert (nodes A u) {nodes A i}
  afterLast : sharpFixedOpeningEvents A b w M T.slope t=
    insert (nodes A s) (insert (nodes A u) {nodes A i})
  different : nodes A u ≠ nodes A i
  thirdDifferent : nodes A s ≠ nodes A i ∧ nodes A s ≠ nodes A u

/-- An observed rank-two frame has at least three literal residual
events. If the base is empty they are all later, without assuming
any of them is a foreign mark rather than a completion. -/
theorem sharp_qzero_select_three_events_of_empty
    {w : Fin 18 → K} {cut : Fin 18} {M : Finset K}
    (T : SharpQZeroFiveOpenings A b w cut M 2)
    (empty : sharpFixedOpeningEvents A b w M T.slope T.base=∅) :
    Nonempty (SharpRankTwoThreeEvents T) := by
  let E := sharpFixedOpeningEvents A b w M T.slope
  change E T.base=∅ at empty
  have budget : 3 ≤ (E cut).card := T.enough
  have ne0 : E cut≠E T.base := by
    intro e
    rw [e,empty,Finset.card_empty] at budget
    omega
  obtain ⟨i,j,bI,jC,s1,p1,_,p2⟩ := sharp_fixed_event_next_literal_step T.measured ne0
  change E j=insert (nodes A i) (E i) at p2
  have ei : E i=∅ := p1.trans empty
  have ej : E j={nodes A i} := by rw [p2,ei,Finset.insert_empty]
  have ne1 : E cut≠E j := by
    intro e
    rw [e,ej,Finset.card_singleton] at budget
    omega
  obtain ⟨u,v,jU,vC,s2,p3,fresh,p4⟩ := sharp_fixed_event_next_literal_step jC ne1
  change E v=insert (nodes A u) (E u) at p4
  change nodes A u ∉ E u at fresh
  have eu : E u={nodes A i} := p3.trans ej
  have ev : E v=insert (nodes A u) {nodes A i} := by rw [p4,eu]
  have different : nodes A u≠nodes A i := by
    intro a
    apply fresh
    rw [eu,a]
    exact Finset.mem_singleton_self _
  have ne2 : E cut≠E v := by
    intro e
    rw [e,ev,Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using different),
      Finset.card_singleton] at budget
    omega
  obtain ⟨s,t,vS,tC,s3,p5,fresh3,p6⟩ := sharp_fixed_event_next_literal_step vC ne2
  change E t=insert (nodes A s) (E s) at p6
  change nodes A s ∉ E s at fresh3
  have es : E s=insert (nodes A u) {nodes A i} := p5.trans ev
  have et : E t=insert (nodes A s) (insert (nodes A u) {nodes A i}) := by rw [p6,es]
  have distinct : nodes A s≠nodes A i ∧ nodes A s≠nodes A u := by
    rw [es] at fresh3
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,And.comm] using fresh3
  exact ⟨⟨i,j,u,v,s,t,bI,jU,vS,tC,s1,s2,s3,ei,ej,eu,ev,es,et,different,distinct⟩⟩

#print axioms sharp_qzero_select_three_events_of_empty
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
