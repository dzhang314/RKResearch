module
public import ERK12WidthEighteenMinimumOneFreeNextOpening
public import ERK12WidthEighteenMinimumOneFreeLinearFalse
public import ERK12WidthEighteenMinimumConsecutiveOpeningsFalse
public import ERKNativeTwoCommonOpeningSets

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- The one-unbegun original central chart is impossible. A residual
following event contradicts the constant flag and a residual preceding
event contradicts the affine flag; the two true openings then pay the
original consecutive-opening exit. -/
theorem actual_minimum_one_unbegun_central_false (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) (C : MinimumLiteralCentralCuts M P.shared) {γ : ℝ}
    (one : P.shared \ minimumLiteralOpeningLabels M P.shared C.j.val={γ}) : False := by
  let J := P.shared
  let O := minimumLiteralOpeningLabels M J
  let B := minimumLiteralResidualLabels M J
  change J \ O C.j.val={γ} at one
  have om : O C.o.val=O C.j.val := C.plateauO
  have bm : B C.o.val=B C.j.val := C.plateauB
  have oneO : J \ O C.o.val={γ} := by rw [om,one]
  obtain ⟨_,nextFresh,nextOpen,nextKeep⟩ := actual_minimum_one_free_next_opening P strict last prot
    Head w4 marker gU rel flags zeroLoud qDegree C one
  change γ∉O C.j.val at nextFresh
  change O C.p.val=insert γ (O C.j.val) at nextOpen
  change B C.p.val=B C.j.val at nextKeep
  have o12 : C.o.val≤12 := (show C.o.val ≤ C.j.val from C.oj).trans
    ((show C.j.val ≤ C.p.val from C.jp).trans C.p12)
  have i12 : C.i.val≤12 := (show C.i.val ≤ C.o.val from C.io).trans o12
  have oldTotal := C.beforeCount
  have midTotal := C.middleCount
  change (O C.i.val).card+(B C.i.val).card=4 at oldTotal
  change (O C.j.val).card+(B C.j.val).card=5 at midTotal
  have gain : (O C.i.val).card+(B C.i.val).card<(O C.o.val).card+(B C.o.val).card := by
    rw [oldTotal,om,bm,midTotal]
    decide
  have event := actual_minimum_literal_event_step strict last prot w4 flags zeroLoud
    P.sharedRoots P.ties o12 C.firstStep gain
  change (nodes A C.i∉O C.i.val ∧ O C.o.val=insert (nodes A C.i) (O C.i.val) ∧ B C.o.val=B C.i.val) ∨
    (nodes A C.i∉B C.i.val ∧ B C.o.val=insert (nodes A C.i) (B C.i.val) ∧ O C.o.val=O C.i.val) at event
  rcases event with ⟨fresh,shape,sameB⟩|⟨fresh,shape,sameO⟩
  · have nextFresh' : γ∉O C.o.val := fun h=>nextFresh (om ▸ h)
    have nextOpen' : O C.p.val=insert γ (O C.o.val) := by rw [om]; exact nextOpen
    obtain ⟨_,apart,_,_,double,finished⟩ := two_literal_common_openings_free_sets
      J (O C.i.val) (O C.o.val) (O C.p.val)
      (minimum_literal_opening_subset M J C.o.val) (minimum_literal_opening_subset M J C.p.val)
      fresh nextFresh' shape nextOpen' oneO
    exact actual_minimum_consecutive_openings_false P strict last prot Head w4 marker gU rel flags
      zeroLoud qDegree C apart double one finished sameB nextKeep
  · have oneI : J \ O C.i.val={γ} := by rw [←sameO,oneO]
    have size := Finset.card_sdiff_of_subset (minimum_literal_opening_subset M J C.i.val)
    have le := Finset.card_le_card (minimum_literal_opening_subset M J C.i.val)
    rw [oneI,Finset.card_singleton] at size
    change 1=J.card-(O C.i.val).card at size
    change (O C.i.val).card ≤ J.card at le
    have budget : (B C.i.val).card+1+J.card=6 := by omega
    exact actual_minimum_one_free_linear_residual_false P strict last prot Head w4 marker gU rel flags
      zeroLoud qDegree i12 o12 C.firstStep.le oneI fresh shape sameO budget

#print axioms actual_minimum_one_unbegun_central_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
