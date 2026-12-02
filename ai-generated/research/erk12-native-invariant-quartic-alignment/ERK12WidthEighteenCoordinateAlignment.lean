module

public import RKTwoLiteralAliasesShape
public import ERK12WidthEighteenLiteralPairExit
public import ERK12WidthEighteenInvariantQuarticAlgebra
public import ERK12WidthEighteenTerminalPairCrop
public import ERK12WidthEighteenMinimumNoDeadSource
public import ERKLastUnitSeedAbsorption
public import ERKSwapParallelTerminalRows

@[expose] public section

/-! # An actual grade-nine coordinate algebra forces same-width alignment -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem stage_seed_at (i : Fin 18) :
    firstSeed A b i=(Aᵀ*ᵥb) i-b i*reflectedClock A i := by
  change reflectedStageRow A b 0 i=_
  have e : reflectedStageWeight A b 0=b := by
    funext k
    simp [reflectedStageWeight]
  simp only [reflectedStageRow,e,Nat.zero_add,Nat.cast_one,one_smul,Pi.sub_apply,
    reflectedStageWeight,pow_one]

omit [CharZero K] in
private theorem swap_relabels_nodes (T : Matrix (Fin 18) (Fin 18) K)
    (e : Equiv.Perm (Fin 18)) :
    nodes (T.submatrix e e)=nodes T ∘ e := by
  have q := erk_permute_phi T e (.leaf ◂ .leaf)
  simpa only [Φ,one_mul] using q

/-- This ingress only needs the actual grade-nine room to be a unital
coordinate subalgebra. It finds both chronological copy representatives
without enumerating partitions, or instead moves a genuine inert live
unit to the literal end and cancels the first residual there. -/
theorem actual_minimum_coordinate_grade_nine_aligns
    (floor : ∀ (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16 → K),
      (∀ i j, i ≤ j → T i j=0) → HasOrder 11 T w → False)
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    (closed : ∀ u∈treeSpace A 9, ∀ v∈treeSpace A 9, u*v∈treeSpace A 9) :
    ∃ (T : Matrix (Fin 18) (Fin 18) K) (w : Fin 18 → K),
      (∀ i j, i ≤ j → T i j=0) ∧ HasOrder 12 T w ∧ firstSeed T w=0 := by
  let t : Fin 18 := pairLast 16
  let p : Fin 18 := pairPenult 16
  let E := treeSpace A 9
  let r := firstSeed A b
  by_cases aligned : firstSeed A b=0
  · exact ⟨A,b,strict,ho,aligned⟩
  have can (U : Matrix (Fin 18) (Fin 18) K) (w : Fin 18 → K)
      (st : ∀ i j, i ≤ j → U i j=0) (ord : HasOrder 12 U w)
      (keep : w t≠0) (unit : nodes U t=1) :
      ∃ (T : Matrix (Fin 18) (Fin 18) K) (v : Fin 18 → K),
        (∀ i j, i ≤ j → T i j=0) ∧ HasOrder 12 T v ∧ firstSeed T v=0 := by
    obtain ⟨x,_,_,order,first⟩ :=
      strict_literal_last_seed_absorption (s:=17) st ord (by decide) keep unit
    exact ⟨literalLastFirstSeedAbsorb U w,w,x,order,first⟩
  have bLive : b t≠0 := by
    intro z
    have gz (i : Fin 18) (hi : 17 ≤ i.val) : b i=0 := by
      have eq : i=t := Fin.ext (by change i.val=17;have :=i.isLt;omega)
      exact eq.symm ▸ z
    let k : 17 ≤ 18 := by decide
    have low := prefix_hasOrder_of_suffix_zero strict ho k gz
    exact (by decide : ¬18 ≤ 17)
      (low.erk_order_twelve_stages_field (prefix_strict_lower strict k))
  by_cases lastUnit : nodes A t=1
  · exact can A b strict ho bLive lastUnit
  have nonunit : reflectedClock A t≠0 := by
    intro z
    exact lastUnit (eq_comm.mp (sub_eq_zero.mp z))
  have endT : ∀ i : Fin 18, t < i → b i=0 :=
    fun i h=>False.elim (not_lt_of_ge (Fin.le_last i) h)
  have zaT : (Aᵀ*ᵥb) t=0 := transpose_tail_zero strict endT le_rfl
  have rt : r t≠0 := by
    show firstSeed A b t≠0
    rw [stage_seed_at,zaT,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero bLive nonunit)
  have one : (1 : Fin 18 → K)∈E := by
    change Φ FiniteRootedTree.leaf A∈treeSpace A 9
    exact Φ_mem_treeSpace A _ (by decide)
  have copyT : ∃ x : Fin 16, ProfileEq E t (pairIn x) := by
    by_contra h
    let v := profileIndicator E t
    have inE : v∈E := profileIndicator_mem one closed t
    have late (i : Fin 18) (l : i.val < 16) : v i=0 := by
      apply profileIndicator_of_ne
      intro ek
      let x : Fin 16 := ⟨i.val,l⟩
      have eq : pairIn x=i := Fin.ext rfl
      exact h ⟨x,eq.symm ▸ ek.symm⟩
    have atT : v t=1 := profileIndicator_of_eq (ProfileEq.refl t)
    exact actual_width_eighteen_paid_terminal_pair_false floor strict ho nonunit
      inE late (by rw [atT]; exact one_ne_zero)
  obtain ⟨x,hx⟩ := copyT
  by_cases copyP : ∃ z : Fin 16, ProfileEq E p (pairIn z)
  · obtain ⟨z,hz⟩ := copyP
    have J := actual_minimum_nonaligned_clock_tight strict ho f6 aligned
    have two : finrank K (annih E)=2 := by
      have e := finrank_annih E
      rw [Fintype.card_fin] at e
      change WidthTreeRank A 9+finrank K (annih E)=18 at e
      rw [J.rankNine] at e
      omega
    have shape := literal_two_aliases_fill_annihilator E two x z hx hz
    exact (actual_minimum_literal_two_copies_false floor strict ho f6 x z shape rt).elim
  have pSingle : profileIndicator E p=coordinate (K:=K) p := by
    classical
    funext i
    by_cases ep : i=p
    · subst i
      rw [profileIndicator_of_eq (ProfileEq.refl p)]
      simp [coordinate]
    · have h : ¬ProfileEq E i p := by
        intro same
        by_cases et : i=t
        · subst i
          exact copyP ⟨x,same.symm.trans hx⟩
        · have il : i.val < 16 := by
            have iP : i.val≠16 := fun q=>ep (Fin.ext q)
            have iT : i.val≠17 := fun q=>et (Fin.ext q)
            have q := i.isLt
            omega
          let z : Fin 16 := ⟨i.val,il⟩
          have ez : pairIn z=i := Fin.ext rfl
          exact copyP ⟨z,ez.symm ▸ same.symm⟩
      rw [profileIndicator_of_ne h]
      simp [coordinate,ep]
  have paidP : coordinate (K:=K) p∈E := pSingle ▸ profileIndicator_mem one closed p
  have high : r∈annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
  have rP : r p=0 := by
    rw [←row_coordinate r p]
    exact mem_annih.mp high _ (treeSpace_mono A (by decide : 9 ≤ 10) paidP)
  have APr : (Aᵀ*ᵥr) p=0 := by
    rw [←row_coordinate (Aᵀ*ᵥr) p]
    change row (mat A.transpose r) (coordinate p)=0
    rw [row_mat_transpose]
    exact mem_annih.mp high _ (mat_treeSpace A 9 paidP)
  have penult (w : Fin 18 → K) : (Aᵀ*ᵥw) p=A t p*w t := by
    change (∑ i : Fin 18,A i p*w i)=A t p*w t
    apply Finset.sum_eq_single t
    · intro i _ diff
      have l : i ≤ p := by
        change i.val ≤ 16
        have e : i.val≠17 := fun q=>diff (Fin.ext q)
        have q := i.isLt
        omega
      rw [strict i p l,zero_mul]
    · simp
  rw [penult] at APr
  have deadTap : A t p=0 := (mul_eq_zero.mp APr).resolve_right rt
  have pLive : b p≠0 := by
    intro raw
    apply actual_width_eighteen_dead_raw_column_false strict ho p raw
    funext i
    rw [show mat A (coordinate p) i=row (A i) (coordinate p) from rfl,row_coordinate]
    by_cases ei : i=t
    · rw [ei,deadTap]
      rfl
    · have l : i ≤ p := by
        change i.val ≤ 16
        have e : i.val≠17 := fun q=>ei (Fin.ext q)
        have q := i.isLt
        omega
      rw [strict i p l]
      rfl
  have unitP : nodes A p=1 := by
    change firstSeed A b p=0 at rP
    rw [stage_seed_at,penult,deadTap,zero_mul,zero_sub,neg_eq_zero] at rP
    exact eq_comm.mp (sub_eq_zero.mp ((mul_eq_zero.mp rP).resolve_left pLive))
  let e : Equiv.Perm (Fin 18) := Equiv.swap p t
  have st : ∀ i j, i ≤ j → (A.submatrix e e) i j=0 := strict_swap_last_two strict deadTap
  have ord : HasOrder 12 (A.submatrix e e) (b ∘ e) := by
    intro u h
    change (u.factorial : K)*row (b ∘ e) (Φ u (A.submatrix e e))=1
    rw [erk_permute_phi,erk_permute_row]
    exact ho u h
  have swap : e t=p := Equiv.swap_apply_right p t
  have weight : (b ∘ e) t≠0 := by
    change b (e t)≠0
    rwa [swap]
  have unit : nodes (A.submatrix e e) t=1 := by
    rw [swap_relabels_nodes]
    change nodes A (e t)=1
    rwa [swap]
  exact can (A.submatrix e e) (b ∘ e) st ord weight unit

/-- All clock-invariant width-eighteen minima of quartic pure rank
four reduce to the aligned case, with no separate eigenchart.
The known width-sixteen order-eleven exclusion remains the one
external certificate callback. -/
theorem actual_minimum_quartic_four_invariant_aligns
    (floor : ∀ (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16 → K),
      (∀ i j, i ≤ j → T i j=0) → HasOrder 11 T w → False)
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f4 : WidthPureRank A 4=4) (f6 : WidthPureRank A 6=6)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A)) ≤ annih (treeSpace A 9)) :
    ∃ (T : Matrix (Fin 18) (Fin 18) K) (w : Fin 18 → K),
      (∀ i j, i ≤ j → T i j=0) ∧ HasOrder 12 T w ∧ firstSeed T w=0 := by
  by_cases aligned : firstSeed A b=0
  · exact ⟨A,b,strict,ho,aligned⟩
  exact actual_minimum_coordinate_grade_nine_aligns floor strict ho f6
    (actual_mul_closed_of_minimum_quartic_four_invariant strict ho f4 f6 aligned stable)

#print axioms actual_minimum_coordinate_grade_nine_aligns
#print axioms actual_minimum_quartic_four_invariant_aligns

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
