module
public import ERK12WidthEighteenMinimumLiteralRawEightPenultimateMark
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev literalRawEightThirdLast18 : Fin 18 := 15

/-- The actual third-last A-transpose column has precisely the
two allowed later donors. No row-sum or reverse-order identity
is hidden in this literal read. -/
theorem mat_transpose_literal_raw_eight_thirdlast
    (strict : ∀ i j,i≤j → A i j=0) (w : Fin 18→K) :
    mat A.transpose w literalRawEightThirdLast18=
      A penultimate18 literalRawEightThirdLast18*w penultimate18+
      A (Fin.last 17) literalRawEightThirdLast18*w (Fin.last 17) := by
  classical
  let S : Finset (Fin 18) := {penultimate18,Fin.last 17}
  have hcut (i : Fin 18) (_ : i∈Finset.univ) (out : i∉S) :
      A i literalRawEightThirdLast18*w i=0 := by
    have ip : i.val≠16 := fun e=>out (by
      have eq : i=penultimate18 := Fin.ext e
      simp [S,eq])
    have it : i.val≠17 := fun e=>out (by
      have eq : i=Fin.last 17 := Fin.ext e
      simp [S,eq])
    have before : i≤literalRawEightThirdLast18 := by
      change i.val≤15
      have := i.isLt
      omega
    rw [strict _ _ before,zero_mul]
  change (∑ i : Fin 18,A i literalRawEightThirdLast18*w i)=_
  calc
    _=∑ i∈S,A i literalRawEightThirdLast18*w i :=
      (Finset.sum_subset (Finset.subset_univ S) hcut).symm
    _=_ := Finset.sum_pair (by decide : penultimate18≠Fin.last 17)

/-- At the maximal cut only three physical rows remain. The
seven visibly paid original labels leave at least three labels
outside the at-most-four early allowed clocks. In consequence
all the late rows really have singleton clocks on the allowed
support, whether or not physical origin is living. -/
theorem original_paid_seven_labels_at_cut14_force_allowed_singletons
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix)
    (S : Finset K) (nS : S.card=7)
    (seen : ∀ x∈S,∃ i : Fin 18,b i≠0 ∧ nodes A i=x)
    (origin : nodes A 0=0) (cut : (ix 2).val=14) :
    ∀ i : Fin 18,ix 2 < i → OriginalAllowedClockSingleton A b i := by
  classical
  let B := (Finset.univ : Finset (Fin 3)).image (fun q=>nodes A (ix q))
  let F := insert (0:K) B
  let T := Finset.Ioi (ix 2)
  have read (q : Fin 3) : nodes A (ix q)∈F :=
    Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩))
  have early (i : Fin 18) (atOrBefore : i ≤ ix 2) (allowed : i=0 ∨ b i≠0) :
      nodes A i∈F := by
    rcases allowed with oi | live
    · subst i
      rw [origin]
      exact Finset.mem_insert_self _ _
    · by_cases same : i=ix 2
      · rw [same]
        exact read 2
      · rcases E.paidPrefix i (lt_of_le_of_ne atOrBefore same) live with zero | first | second
        · rw [zero]
          exact Finset.mem_insert_self _ _
        · rw [first]
          exact read 0
        · rw [second]
          exact read 1
  have dB : B.card≤3 := Finset.card_image_le.trans (by simp)
  have dF0 : F.card≤B.card+1 := Finset.card_insert_le _ _
  have dF : F.card≤4 := by omega
  have needed : 3≤(S\F).card := by
    have spend : S.card≤(S\F).card+F.card := Finset.card_le_card_sdiff_add_card
    omega
  have places : S\F⊆T.image (nodes A) := by
    intro x hx
    obtain ⟨sx,fx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i,live,readAt⟩ := seen x sx
    have later : ix 2 < i := by
      by_contra notLater
      apply fx
      rw [←readAt]
      exact early i (le_of_not_gt notLater) (Or.inr live)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_Ioi.mpr later,readAt⟩
  have dT : T.card=3 := by
    calc
      T.card=17-(ix 2).val := by
        change (Finset.Ioi (ix 2)).card=_
        rw [Fin.card_Ioi]
      _=3 := by rw [cut]
  have imgCap : (T.image (nodes A)).card≤T.card := Finset.card_image_le
  have imgLow := Finset.card_le_card places
  have cov : S\F=T.image (nodes A) :=
    Finset.eq_of_subset_of_card_le places (by omega)
  have dImg : (T.image (nodes A)).card=T.card := by omega
  have inj := Finset.injOn_of_card_image_eq dImg
  intro i later j allowed agrees
  have iT : i∈T := Finset.mem_Ioi.mpr later
  have iExtra : nodes A i∈S\F := by
    rw [cov]
    exact Finset.mem_image_of_mem _ iT
  have jLater : ix 2 < j := by
    by_contra notLater
    apply (Finset.mem_sdiff.mp iExtra).2
    rw [←agrees]
    exact early j (le_of_not_gt notLater) allowed
  exact inj (Finset.mem_Ioi.mpr jLater) iT agrees

variable [CharZero K]

/-- With singleton third-last and penultimate allowed clocks, the
actual quadratic and transpose reads are both zero at q=15.
The terminal Y-weighted column vanishes in h_q, but it is h_t=0
from the established alignment that removes the terminal in
(Aᵀh)_q. The remaining donor A_{p,q} must be both zero and
nonzero. The internal raw mark is earned in the predecessor. -/
theorem actual_minimum_literal_raw_eight_two_late_allowed_singletons_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (pSingle : OriginalAllowedClockSingleton A b penultimate18)
    (qSingle : OriginalAllowedClockSingleton A b literalRawEightThirdLast18) :
    False := by
  let q := literalRawEightThirdLast18
  let y := reflectedClock A
  let h := quadraticSeed A b
  have alignment := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  have Prot := actual_minimum_literal_raw_eight_protected_of_alignment
    strict ho f6 last axis raw eight alignment
  obtain ⟨_,_,_,_,late⟩ :=
    actual_minimum_literal_entirely_raw_eight_timing_band strict ho f6 last axis raw eight
  have live : b q≠0 := late q (by decide)
  obtain ⟨_,_,other⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have qt : q≠t := fun same=>(by decide : q≠Fin.last 17) (same.trans Prot.lastPhysical)
  have yq : y q≠0 := sub_ne_zero.mpr (other q qt live).1.symm
  obtain ⟨_,vanish⟩ :=
    actual_minimum_literal_raw_eight_penultimate_mark strict ho f6 last axis raw eight pSingle
  obtain ⟨hq,gq⟩ := vanish q (by decide) (Or.inr live) qSingle
  have yt : y (Fin.last 17)=0 := Prot.terminal
  have ht : h (Fin.last 17)=0 := Prot.terminalH
  have readH : h q=2*(A penultimate18 q*(y penultimate18*b penultimate18))-b q*(y q)^2 := by
    change quadraticSeed A b literalRawEightThirdLast18=_
    rw [quadratic_seed_literal]
    change (2:K)*mat A.transpose (diag y b) literalRawEightThirdLast18-
      diag y (diag y b) q=_
    rw [mat_transpose_literal_raw_eight_thirdlast strict]
    have diagT : diag y b (Fin.last 17)=0 := by rw [diag_apply,yt,zero_mul]
    rw [diagT,mul_zero,add_zero]
    change (2:K)*(A penultimate18 q*(y penultimate18*b penultimate18))-
      y q*(y q*b q)=_
    ring
  have edge : A penultimate18 q≠0 := by
    intro zero
    rw [zero,zero_mul,mul_zero,zero_sub] at readH
    exact (neg_ne_zero.mpr (mul_ne_zero live (pow_ne_zero 2 yq))) (readH.symm.trans hq)
  have readG : mat A.transpose h q=A penultimate18 q*h penultimate18 := by
    change mat A.transpose h literalRawEightThirdLast18=_
    rw [mat_transpose_literal_raw_eight_thirdlast strict,ht,mul_zero,add_zero]
  exact (mul_ne_zero edge Prot.penHLive) (readG.symm.trans gq)

/-- The original literal entirely-raw exact-eight tableau cannot
place its third distinct nonzero living clock at Fin index 14.
The smaller cutoffs 11–13 remain separate. -/
theorem actual_minimum_literal_raw_eight_maximal_cut_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=14) :
    False := by
  classical
  let S := insert (1:K) (originalOffUnitSignedScores A b)
  have nS : S.card=7 := by
    change (insert (1:K) (originalOffUnitSignedScores A b)).card=7
    rw [Finset.card_insert_of_notMem one_not_original_offunit_signed_scores,
      (actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw).1]
  have covers (x : K) (sx : x∈S) :
      ∃ i : Fin 18,b i≠0 ∧ nodes A i=x := by
    rcases Finset.mem_insert.mp sx with rfl | score
    · exact ⟨t,last.live,actual_last_active_E6_axis_is_unit strict ho last axis⟩
    · exact original_offunit_signed_score_living_witness score
  have origin : nodes A 0=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have singles := original_paid_seven_labels_at_cut14_force_allowed_singletons E S nS covers origin cut
  have afterP : ix 2 < penultimate18 := by change (ix 2).val<16; omega
  have afterQ : ix 2 < literalRawEightThirdLast18 := by change (ix 2).val<15; omega
  exact actual_minimum_literal_raw_eight_two_late_allowed_singletons_false strict ho f6 last axis raw eight
    (singles _ afterP) (singles _ afterQ)

theorem actual_minimum_literal_entirely_raw_eight_timing_without_cut14
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8) :
    ∃ ix : Fin 3→Fin 18,EarlyThreeLivingDonorRows A b ix ∧
      (11:ℕ) ≤ (ix 2).val ∧ (ix 2).val ≤ 13 ∧
      ∀ i : Fin 18,(14:ℕ) ≤ i.val → b i≠0 := by
  obtain ⟨ix,E,lo,hi,late⟩ :=
    actual_minimum_literal_entirely_raw_eight_timing_band strict ho f6 last axis raw eight
  have notMax : (ix 2).val≠14 :=
    actual_minimum_literal_raw_eight_maximal_cut_false strict ho f6 last axis raw eight E
  exact ⟨ix,E,lo,by omega,late⟩

#print axioms mat_transpose_literal_raw_eight_thirdlast
#print axioms original_paid_seven_labels_at_cut14_force_allowed_singletons
#print axioms actual_minimum_literal_raw_eight_two_late_allowed_singletons_false
#print axioms actual_minimum_literal_raw_eight_maximal_cut_false
#print axioms actual_minimum_literal_entirely_raw_eight_timing_without_cut14

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
