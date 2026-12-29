module
public import RKCert.ReviewedNative.ERKFiniteTreeRankCompression
public import RKCert.ReviewedNative.PrefixLocalization

@[expose] public section
namespace RKResearch.Certified.PrefixRankCompression
open RKResearch FiniteRootedTree PrefixRowModule Module Graded
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {p n : ℕ}

/-- A dependent family of prefix rows permits one chronological stage
deletion, preserving the entire space of obtainable outputs. The
retained diagonal is unchanged, hence so is any common diagonal. -/
theorem delete_dependent (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hA : ∀ i j, i < j → A i j = 0)
    (h : ¬ Function.Injective (outputMap A p)) :
    ∃ B : Matrix (Fin n) (Fin n) K,
      (∀ i j, i < j → B i j = 0) ∧
      (∀ a, (∀ i, A i i = a) → ∀ i, B i i = a) ∧
      (outputMap B p).range = (outputMap A p).range := by
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp h
  let r := x-y
  have hr : outputMap A p r = 0 := by simp [r,hxy]
  have hrne : r ≠ 0 := sub_ne_zero.mpr hne
  let T := (Finset.univ : Finset (Fin (n+1))).filter fun j => r j ≠ 0
  have hT : T.Nonempty := by
    by_contra none
    apply hrne
    funext j
    by_contra bad
    exact none ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,bad⟩⟩
  let i := T.max' hT
  have active : r i ≠ 0 := (Finset.mem_filter.mp (T.max'_mem hT)).2
  have latest : ∀ j, i < j → r j = 0 := by
    intro j hj
    by_contra bad
    exact (not_le_of_gt hj) (T.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,bad⟩))
  have rel (t : FiniteRootedTree) (ht : t.order.val ≤ p) :
      (∑ j,r j*Φ t A j) = 0 := congrFun hr ⟨t,ht⟩
  obtain ⟨B,hB,hdiag,hsame,hout⟩ := prefix_relation_delete_uniform hA r i active latest rel
  refine ⟨B,hB,fun a ha j => (hdiag j).trans (ha _),le_antisymm ?_ ?_⟩
  · rw [outputMap_range,outputMap_range,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    have he : stagePrefix B j p = stagePrefix A (i.succAbove j) p :=
      funext fun t => hsame t.val t.property j
    change stagePrefix B j p ∈ Submodule.span K (Set.range (fun j => stagePrefix A j p))
    rw [he]
    exact Submodule.subset_span ⟨_,rfl⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨w,hw⟩ := hout b
    exact ⟨w,funext fun t => hw t.val t.property⟩

/-- Every lower-triangular tableau has a prefix-equivalent stage matrix
of exactly its output-map rank, preserving any prescribed common
diagonal. The result is uniform over all choices of output weights. -/
theorem compress_to_prefix_rank (s : ℕ) (A : Matrix (Fin s) (Fin s) K)
    (hA : ∀ i j, i < j → A i j = 0) :
    ∃ B : Matrix (Fin (finrank K (outputMap A p).range)) (Fin (finrank K (outputMap A p).range)) K,
      (∀ i j, i < j → B i j = 0) ∧
      (∀ a, (∀ i, A i i = a) → ∀ i, B i i = a) ∧
      (outputMap B p).range = (outputMap A p).range := by
  induction s using Nat.strong_induction_on
  rename_i s ih
  by_cases hinj : Function.Injective (outputMap A p)
  · have hdim : finrank K (outputMap A p).range = s := by
      rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    rw [hdim]
    exact ⟨A,hA,fun _ h => h,rfl⟩
  · cases s with
    | zero =>
      exact (hinj (fun b c _ => funext fun j => Fin.elim0 j)).elim
    | succ s =>
      obtain ⟨B,hB,hd,hout⟩ := delete_dependent A hA hinj
      obtain ⟨C,hC,hdC,houtC⟩ := ih s (Nat.lt_succ_self s) B hB
      rw [←hout]
      exact ⟨C,hC,fun a ha => hdC a (hd a ha),houtC⟩


/-- Any universal fixed stage matrix has width at least the dimension
of the recursively feasible prefix module. No sparsity is needed. -/
theorem universal_width_lower (s : ℕ) (A : Matrix (Fin s) (Fin s) K)
    (h : (outputMap A p).range = feasible K p) :
    finrank K (feasible K p) ≤ s := by
  rw [←h]
  exact (LinearMap.finrank_range_le (outputMap A p)).trans_eq (by simp)

theorem feasible_fg (p : ℕ) : (feasible K p).FG := by
  letI := PrefixLocalization.finite_prefix_index p
  letI := Fintype.ofFinite {t : FiniteRootedTree // t.order.val ≤ p}
  exact (Submodule.fg_iff_finiteDimensional _).mpr inferInstance

/-- The sharp universal stage count holds for every field, every
positive order cutoff, and every prescribed common diagonal. Zero
diagonal gives the same optimal bound for ERK. -/
theorem universal_sdirk_optimal (p : ℕ) (hp : 0 < p) (a : K) :
    ∃ A : Matrix (Fin (finrank K (feasible K p))) (Fin (finrank K (feasible K p))) K,
      (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = a) ∧
      (outputMap A p).range = feasible K p := by
  obtain ⟨s,A,hA,hd,hout⟩ := (universal_sdirk_iff_fg hp a).mpr (feasible_fg p)
  obtain ⟨B,hB,hdB,houtB⟩ := compress_to_prefix_rank s A hA
  rw [←hout]
  exact ⟨B,hB,hdB a hd,houtB⟩

theorem universal_erk_optimal (p : ℕ) (hp : 0 < p) :
    ∃ A : Matrix (Fin (finrank K (feasible K p))) (Fin (finrank K (feasible K p))) K,
      (∀ i j, i ≤ j → A i j = 0) ∧ (outputMap A p).range = feasible K p := by
  obtain ⟨A,hA,hd,hout⟩ := universal_sdirk_optimal p hp (0 : K)
  refine ⟨A,fun i j hij => ?_,hout⟩
  rcases lt_or_eq_of_le hij with h|rfl
  · exact hA _ _ h
  · exact hd _

end
end RKResearch.Certified.PrefixRankCompression
