module
public import RKCert.ReviewedNative.Chronological.SectionRunRate

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

theorem coordinatePivots_card (U : Submodule K (Fin n→K)) :
    (coordinatePivots U).card=finrank K U :=
  @pivots_card K ↥U _ U.addCommGroup U.module n
    (FiniteDimensional.finiteDimensional_submodule U) (coordinateReads U) (coordinateReads_separate U)

/-- Each pivot has an actual vector whose first nonzero coordinate is
that pivot. Conversely such a vector witnesses the pivot. -/
theorem coordinatePivots_of_leading (U : Submodule K (Fin n→K))
    (i : Fin n) (w : U) (hw : ∀ j : Fin n,j < i→w.val j=0) (hne : w.val i≠0) :
    i∈coordinatePivots U := by
  apply (mem_pivots (coordinateReads U) i).mpr
  intro h
  let Z := (Module.Dual.eval K U w).ker
  have hz : earlier (K:=K) (coordinateReads U) i≤Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact hw j hj
  exact hne (hz h)

theorem coordinatePivots_suffix (U : Submodule K (Fin n→K)) (a : ℕ) :
    coordinatePivots (U⊓naturalSuffix a)=
      (coordinatePivots U).filter (fun i=>a≤ i.val) := by
  ext i
  simp only [Finset.mem_filter]
  constructor
  · intro hi
    refine ⟨coordinatePivots_mono inf_le_left hi,?_⟩
    by_contra hn
    have hz : coordinateReads (U⊓naturalSuffix a) i=0 := by
      ext z
      exact z.property.2 i (lt_of_not_ge hn)
    exact (mem_pivots _ _).mp hi (by rw [hz]; exact Submodule.zero_mem _)
  · rintro ⟨hi,ha⟩
    let v := reducedPivotBasis U ⟨i,hi⟩
    have hv : v.val∈U⊓naturalSuffix a := by
      refine ⟨v.property,?_⟩
      intro j hj
      exact reducedPivotBasis_prefix_zero U ⟨i,hi⟩ j (Fin.lt_def.mpr (lt_of_lt_of_le hj ha))
    apply coordinatePivots_of_leading (U⊓naturalSuffix a) i ⟨v.val,hv⟩
    · intro j hj
      exact reducedPivotBasis_prefix_zero U ⟨i,hi⟩ j hj
    · change (reducedPivotBasis U ⟨i,hi⟩).val i≠0
      change (reducedPivotBasis U ⟨i,hi⟩).val (⟨i,hi⟩ : coordinatePivots U).val≠0
      rw [reducedPivotBasis_read]
      simp

theorem suffix_rank_card (U : Submodule K (Fin n→K)) (a : ℕ) :
    finrank K (U⊓naturalSuffix a : Submodule K (Fin n→K))=
      ((coordinatePivots U).filter (fun i=>a≤ i.val)).card := by
  rw [← coordinatePivots_suffix,coordinatePivots_card]

def activePositions (D V : Submodule K (Fin n→K)) : Finset (Fin n) :=
  coordinatePivots V \ coordinatePivots D

def birthPositions (W : ℕ→Submodule K (Fin n→K)) (j : ℕ) : Finset (Fin n) :=
  coordinatePivots (W (j+1)) \ coordinatePivots (W j)

theorem activePositions_card (D V : Submodule K (Fin n→K)) (h : D≤V) :
    (activePositions D V).card=finrank K V-finrank K D := by
  rw [activePositions,Finset.card_sdiff_of_subset (coordinatePivots_mono h),coordinatePivots_card,coordinatePivots_card]

theorem activePositions_suffix_card (D V : Submodule K (Fin n→K)) (h : D≤V) (a : ℕ) :
    ((activePositions D V).filter (fun i=>a≤ i.val)).card=suffixVisibleDim D V a := by
  rw [suffixVisibleDim,suffix_rank_card,suffix_rank_card]
  have he : (activePositions D V).filter (fun i=>a≤ i.val)=
    ((coordinatePivots V).filter (fun i=>a≤ i.val)) \ ((coordinatePivots D).filter (fun i=>a≤ i.val)) := by
    ext i
    simp only [activePositions,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [he,Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ (coordinatePivots_mono h))]

theorem birthPositions_card (W : ℕ→Submodule K (Fin n→K)) (hW : Monotone W) (j : ℕ) :
    (birthPositions W j).card=finrank K (W (j+1))-finrank K (W j) :=
  activePositions_card _ _ (hW (Nat.le_succ _))

theorem birthPositions_suffix_card (W : ℕ→Submodule K (Fin n→K)) (hW : Monotone W)
    (j a : ℕ) :
    ((birthPositions W j).filter (fun i=>a≤ i.val)).card=
      finrank K (W (j+1)⊓naturalSuffix a : Submodule K (Fin n→K))-
        finrank K (W j⊓naturalSuffix a : Submodule K (Fin n→K)) :=
  activePositions_suffix_card _ _ (hW (Nat.le_succ _)) a

theorem activePositions_interval_card (D V : Submodule K (Fin n→K)) (h : D≤V)
    (a b : ℕ) (hab : a≤b) :
    ((activePositions D V).filter (fun i=>a≤ i.val ∧ i.val < b)).card=
      finrank K (sectionSpace V a b)-finrank K (sectionSpace D a b) := by
  rw [section_visible_rank D V h a b hab,← activePositions_suffix_card D V h a,
    ← activePositions_suffix_card D V h b]
  have he : (activePositions D V).filter (fun i=>a≤ i.val ∧ i.val < b)=
    ((activePositions D V).filter (fun i=>a≤ i.val)) \ ((activePositions D V).filter (fun i=>b≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨h,ha,hb⟩
      exact ⟨⟨h,ha⟩,fun hc=>not_le_of_gt hb hc.2⟩
    · rintro ⟨⟨h,ha⟩,hb⟩
      exact ⟨h,ha,lt_of_not_ge (fun hc=>hb ⟨h,hc⟩)⟩
  rw [he,Finset.card_sdiff_of_subset]
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1,hab.trans hi.2⟩


theorem birthPositions_interval_card (W : ℕ→Submodule K (Fin n→K)) (hW : Monotone W)
    (j a b : ℕ) (hab : a≤b) :
    ((birthPositions W j).filter (fun i=>a≤ i.val ∧ i.val < b)).card=
      finrank K (sectionSpace (W (j+1)) a b)-finrank K (sectionSpace (W j) a b) :=
  activePositions_interval_card _ _ (hW (Nat.le_succ _)) a b hab

theorem windowMarks_card_sum (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (a t : ℕ) :
    (∑ u∈Finset.range t,((birthPositions D (a+u)).card+(birthPositions V (a+u)).card))=
      windowMarks D V a (a+t) := by
  simp only [birthPositions_card D hD,birthPositions_card V hV]
  exact windowMarks_sum D V hD hV a t

theorem windowMarks_le_twice_stages (D V : ℕ→Submodule K (Fin n→K)) (a b : ℕ) :
    windowMarks D V a b≤2*n := by
  have hd := Submodule.finrank_le (D b)
  have hv := Submodule.finrank_le (V b)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd hv
  unfold windowMarks
  omega

theorem section_windowMarks_card_sum (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (g t a b : ℕ) (hab : a≤b) :
    (∑ u∈Finset.range t,(((birthPositions D (g+u)).filter (fun i=>a≤ i.val ∧ i.val < b)).card+
      ((birthPositions V (g+u)).filter (fun i=>a≤ i.val ∧ i.val < b)).card))=
      (finrank K (sectionSpace (D (g+t)) a b)-finrank K (sectionSpace (D g) a b))+
        (finrank K (sectionSpace (V (g+t)) a b)-finrank K (sectionSpace (V g) a b)) := by
  simp only [birthPositions_interval_card D hD _ _ _ hab,birthPositions_interval_card V hV _ _ _ hab]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ,ih]
    have hd0 := Submodule.finrank_mono (sectionSpace_mono (hD (show g≤g+t from by omega)) a b)
    have hd1 := Submodule.finrank_mono (sectionSpace_mono (hD (show g+t≤g+(t+1) from by omega)) a b)
    have hv0 := Submodule.finrank_mono (sectionSpace_mono (hV (show g≤g+t from by omega)) a b)
    have hv1 := Submodule.finrank_mono (sectionSpace_mono (hV (show g+t≤g+(t+1) from by omega)) a b)
    have he : g+(t+1)=g+t+1 := by omega
    rw [he] at hd1 hv1 ⊢
    omega

def markImbalance (D V : ℕ→Submodule K (Fin n→K)) (j a : ℕ) : ℕ :=
  ((activePositions (D j) (V j)).card-(activePositions (D (j+1)) (V (j+1))).card)+
    suffixVisibleDim (D (j+1)) (V (j+1)) a-suffixVisibleDim (D j) (V j) a

theorem filter_prefix_suffix_card (S : Finset (Fin n)) (a : ℕ) :
    (S.filter (fun i=>i.val < a)).card+(S.filter (fun i=>a≤ i.val)).card=S.card := by
  simpa only [not_lt] using Finset.card_filter_add_card_filter_not (s:=S) (p:=fun i=>i.val < a)

/-- The two mark formulas, with a verified nonnegative imbalance
from the global inclusion excess. -/
theorem markImbalance_formulas (D V : ℕ→Submodule K (Fin n→K))
    (hD : Monotone D) (hV : Monotone V) (hDV : ∀ j,D j≤V j)
    (j a : ℕ)
    (hk : finrank K (V j⊓D (j+1) : Submodule K (Fin n→K))≤finrank K (D j)+
      ((activePositions (D j) (V j)).card-(activePositions (D (j+1)) (V (j+1))).card)) :
    let m := (activePositions (D j) (V j)).card
    let m' := (activePositions (D (j+1)) (V (j+1))).card
    let h := markImbalance D V j a
    h+((birthPositions D j).filter (fun i=>a≤ i.val)).card=
      (m-m')+((birthPositions V j).filter (fun i=>a≤ i.val)).card ∧
    h+((birthPositions V j).filter (fun i=>i.val < a)).card=
      (m'-m)+((birthPositions D j).filter (fun i=>i.val < a)).card := by
  have hsign := suffix_inclusion_excess (D j) (V j) (D (j+1)) (V (j+1)) (hDV j)
    (hD (Nat.le_succ _)) (hV (Nat.le_succ _)) (hDV (j+1)) _ hk a
  have h1 := birthPositions_suffix_card D hD j a
  have h2 := birthPositions_suffix_card V hV j a
  have h3 := birthPositions_card D hD j
  have h4 := birthPositions_card V hV j
  have h5 := activePositions_card (D j) (V j) (hDV j)
  have h6 := activePositions_card (D (j+1)) (V (j+1)) (hDV (j+1))
  have h7 := filter_prefix_suffix_card (birthPositions D j) a
  have h8 := filter_prefix_suffix_card (birthPositions V j) a
  have h9 := Submodule.finrank_mono (inf_le_inf_right (naturalSuffix (K:=K) (n:=n) a) (hDV j))
  have h10 := Submodule.finrank_mono (inf_le_inf_right (naturalSuffix (K:=K) (n:=n) a) (hDV (j+1)))
  have h11 := Submodule.finrank_mono (inf_le_inf_right (naturalSuffix (K:=K) (n:=n) a) (hD (Nat.le_succ j)))
  have h12 := Submodule.finrank_mono (inf_le_inf_right (naturalSuffix (K:=K) (n:=n) a) (hV (Nat.le_succ j)))
  have h13 := Submodule.finrank_mono (hDV j)
  have h14 := Submodule.finrank_mono (hDV (j+1))
  have h15 := Submodule.finrank_mono (hD (Nat.le_succ j))
  have h16 := Submodule.finrank_mono (hV (Nat.le_succ j))
  change finrank K (D j⊓naturalSuffix a : Submodule K (Fin n→K))≤finrank K (D (j+1)⊓naturalSuffix a : Submodule K (Fin n→K)) at h11
  change finrank K (V j⊓naturalSuffix a : Submodule K (Fin n→K))≤finrank K (V (j+1)⊓naturalSuffix a : Submodule K (Fin n→K)) at h12
  change finrank K (D j)≤finrank K (D (j+1)) at h15
  change finrank K (V j)≤finrank K (V (j+1)) at h16
  dsimp only [markImbalance,suffixVisibleDim] at *
  rw [h5,h6] at hsign ⊢
  omega


theorem filter_prefix_increment_card (S : Finset (Fin n)) (a b : ℕ) (hab : a≤b) :
    (S.filter (fun i=>i.val < a)).card+
      (S.filter (fun i=>a≤ i.val ∧ i.val < b)).card=(S.filter (fun i=>i.val < b)).card := by
  have hdis : Disjoint (S.filter (fun i=>i.val < a)) (S.filter (fun i=>a≤ i.val ∧ i.val < b)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_filter] at hi hj
    exact (not_le_of_gt hi.2) hj.2.1
  have he : (S.filter (fun i=>i.val < a))∪(S.filter (fun i=>a≤ i.val ∧ i.val < b))=
      S.filter (fun i=>i.val < b) := by
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hs,ha⟩|⟨hs,_,hb⟩)
      · exact ⟨hs,lt_of_lt_of_le ha hab⟩
      · exact ⟨hs,hb⟩
    · rintro ⟨hs,hb⟩
      by_cases ha : i.val < a
      · exact Or.inl ⟨hs,ha⟩
      · exact Or.inr ⟨hs,le_of_not_gt ha,hb⟩
  rw [← Finset.card_union_of_disjoint hdis,he]

theorem markImbalance_bounds (D V : ℕ→Submodule K (Fin n→K))
    (hD : Monotone D) (hV : Monotone V) (hDV : ∀ j,D j≤V j)
    (j a : ℕ)
    (hk : finrank K (V j⊓D (j+1) : Submodule K (Fin n→K))≤finrank K (D j)+
      ((activePositions (D j) (V j)).card-(activePositions (D (j+1)) (V (j+1))).card))
    (hlip : (activePositions (D j) (V j)).card≤(activePositions (D (j+1)) (V (j+1))).card+1)
    (hlip' : (activePositions (D (j+1)) (V (j+1))).card≤(activePositions (D j) (V j)).card+1) :
    markImbalance D V j a≤1+min ((birthPositions D j).filter (fun i=>i.val < a)).card
      ((birthPositions V j).filter (fun i=>a≤ i.val)).card := by
  have h := markImbalance_formulas D V hD hV hDV j a hk
  dsimp only at h
  omega

theorem markImbalance_interval_lipschitz (D V : ℕ→Submodule K (Fin n→K))
    (hD : Monotone D) (hV : Monotone V) (hDV : ∀ j,D j≤V j)
    (j a b : ℕ) (hab : a≤b)
    (hk : finrank K (V j⊓D (j+1) : Submodule K (Fin n→K))≤finrank K (D j)+
      ((activePositions (D j) (V j)).card-(activePositions (D (j+1)) (V (j+1))).card)) :
    let M := ((birthPositions D j).filter (fun i=>a≤ i.val ∧ i.val < b)).card+
      ((birthPositions V j).filter (fun i=>a≤ i.val ∧ i.val < b)).card
    markImbalance D V j a≤markImbalance D V j b+M ∧
      markImbalance D V j b≤markImbalance D V j a+M := by
  have ha := (markImbalance_formulas D V hD hV hDV j a hk).2
  have hb := (markImbalance_formulas D V hD hV hDV j b hk).2
  have hd := filter_prefix_increment_card (birthPositions D j) a b hab
  have hv := filter_prefix_increment_card (birthPositions V j) a b hab
  dsimp only at *
  omega

end
end RKResearch.Certified.Graded.Chronological
