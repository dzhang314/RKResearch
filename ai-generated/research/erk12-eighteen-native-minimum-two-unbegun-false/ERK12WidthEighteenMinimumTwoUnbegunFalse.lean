module
public import ERK12WidthEighteenMinimumLiteralEventGeometry
public import ERK12WidthEighteenMinimumFreeCardinalPaidAdvance
public import ERK12NativeTwoFreePayoutOneParameter

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- Two genuinely unbegun fixed roots cannot survive at the actual
fifth observation. A residual sixth observation overpays the
numerator; an opening sixth forces two independent true cardinal
columns into a one-parameter output on four fixed roots. -/
theorem actual_minimum_two_unbegun_central_false (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {i o : Fin 18} (o12 : o.val≤12)
    (step : o.val=i.val+1) :
    let J := P.shared
    let O := minimumLiteralOpeningLabels M J
    let B := minimumLiteralResidualLabels M J
    (O i.val).card+(B i.val).card=5 →
    (O o.val).card+(B o.val).card=6 →
    (J \ O i.val).card=2 → False := by
  dsimp only
  let J := P.shared
  let O := minimumLiteralOpeningLabels M J
  let B := minimumLiteralResidualLabels M J
  intro before after free2
  change (O i.val).card+(B i.val).card=5 at before
  change (O o.val).card+(B o.val).card=6 at after
  change (J \ O i.val).card=2 at free2
  have i12 : i.val≤12 := by omega
  have debt := P.totalDegree.trans_le qDegree
  have opSub (n : ℕ) : O n⊆J := minimum_literal_opening_subset M J n
  have spent := Finset.card_sdiff_of_subset (opSub i.val)
  have le := Finset.card_le_card (opSub i.val)
  rw [free2] at spent
  change P.q.natDegree+J.card≤2 at debt
  have j2 : J.card=2 := by omega
  have old0 : (O i.val).card=0 := by omega
  have empty : O i.val=∅ := Finset.card_eq_zero.mp old0
  have grow : (O i.val).card+(B i.val).card<(O o.val).card+(B o.val).card := by
    rw [before,after]
    decide
  have evt := actual_minimum_literal_event_step strict last prot w4 flags zeroLoud
    P.sharedRoots P.ties o12 step grow
  change (nodes A i∉O i.val ∧ O o.val=insert (nodes A i) (O i.val) ∧ B o.val=B i.val) ∨
    (nodes A i∉B i.val ∧ B o.val=insert (nodes A i) (B i.val) ∧ O o.val=O i.val) at evt
  rcases evt with ⟨fresh,shape,sameB⟩|⟨_,_,sameO⟩
  · let a := nodes A i
    have opens : a∈O o.val := by rw [shape]; exact Finset.mem_insert_self _ _
    have aJ := opSub _ opens
    have outO : (O o.val).card=1 := by rw [shape,Finset.card_insert_of_notMem fresh,old0]
    have outB : (B o.val).card=5 := by omega
    have rem : (J \ O o.val).card=1 := by rw [Finset.card_sdiff_of_subset (opSub _),j2,outO]
    obtain ⟨d,one⟩ := Finset.card_eq_one.mp rem
    have still : d∈J \ O o.val := by rw [one]; exact Finset.mem_singleton_self _
    have dJ := (Finset.mem_sdiff.mp still).1
    have different : a≠d := fun e=>(Finset.mem_sdiff.mp still).2 (e ▸ opens)
    have aFree : a∈J \ O i.val := Finset.mem_sdiff.mpr ⟨aJ,fresh⟩
    have dFree : d∈J \ O i.val := by rw [empty,Finset.sdiff_empty]; exact dJ
    let S := P.grid.erase d
    have four : S.card=4 := by
      change (P.grid.erase d).card=4
      rw [Finset.card_erase_of_mem (P.sharedSubset dJ),P.five]
    have columns (e : ℝ) (eFree : e∈J \ O i.val) :
        ∃ k : ℝ,∀ x∈S,(primitive (cardinalInput e)).eval x=minimumResidualWeight P o.val x*k := by
      obtain ⟨K,Kd,zeros,read⟩ := actual_minimum_free_cardinal_paid_advance P strict last prot
        Head w4 flags zeroLoud qDegree i12 o12 (by omega) eFree
      change K.natDegree+J.card≤7 at Kd
      have dK : K.natDegree≤(B o.val).card+0 := by omega
      obtain ⟨T,Td,rep⟩ := finite_clock_factors_divide_paid_polynomial (B o.val) K (s:=0) dK zeros
      have isConst : T=C (T.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      refine ⟨T.coeff 0,fun x xs=>?_⟩
      obtain ⟨xd,xm⟩ := Finset.mem_erase.mp xs
      have live : x∉J \ O o.val := by rw [one,Finset.mem_singleton]; exact xd
      have v := read x xm live
      rw [rep,eval_mul,isConst,eval_C,←mul_assoc] at v
      exact v
    obtain ⟨m,paidA⟩ := columns a aFree
    obtain ⟨n,paidD⟩ := columns d dFree
    exact two_distinct_free_cardinal_payouts_not_one_parameter S four
      (fun x xs=>(P.roots x).mp (Finset.mem_of_mem_erase xs))
      ((P.sharedRoots a).mp aJ).1 ((P.sharedRoots d).mp dJ).1 different
      (minimumResidualWeight P o.val) m n paidA paidD
  · have outB : (B o.val).card=6 := by rw [sameO,old0,zero_add] at after; exact after
    have pieces : (J \ O i.val).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,af⟩ := pieces
    have over : 7<(B o.val).card+J.card := by rw [outB,j2]; decide
    exact actual_minimum_free_cardinal_overpaid_false P strict last prot Head w4 flags zeroLoud
      qDegree i12 o12 (by omega) af over

/-- The real original central cut has at most one actually free
common axis when the delayed numerator is nonzero. -/
theorem actual_minimum_central_at_most_one_unbegun (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) (cut : MinimumLiteralCentralCuts M P.shared) :
    (P.shared \ minimumLiteralOpeningLabels M P.shared cut.j.val).card≤1 := by
  by_contra! h
  have degree := P.totalDegree.trans_le qDegree
  have sub := Finset.card_le_card (Finset.sdiff_subset (s:=P.shared)
    (t:=minimumLiteralOpeningLabels M P.shared cut.j.val))
  have two : (P.shared \ minimumLiteralOpeningLabels M P.shared cut.j.val).card=2 := by omega
  exact actual_minimum_two_unbegun_central_false P strict last prot Head w4 flags zeroLoud
    qDegree cut.p12 cut.secondStep cut.middleCount cut.afterCount two

#print axioms actual_minimum_two_unbegun_central_false
#print axioms actual_minimum_central_at_most_one_unbegun

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
