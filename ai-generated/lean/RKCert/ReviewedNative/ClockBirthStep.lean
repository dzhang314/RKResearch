module

public import RKCert.ReviewedNative.PaidClockWeightSchedule

@[expose] public section

/-! # Assign a fresh birth's clocks with older values already fixed -/

namespace RKResearch.Certified.PaidClockWeightSchedule

open ParametricNodalMoments AffineClockQuadrature

/-- The actual Gram evaluation is invariant under injective naming of
the same physical bank. The nodal product and paid moment matrix are
unchanged, not merely their dimensions. -/
theorem eval_sampleGramGate_image {σ τ K : Type*} [DecidableEq σ] [DecidableEq τ] [Field K]
    (place : σ ↪ τ) (S : Finset σ) (x : τ → K) (r : ℕ) :
    MvPolynomial.eval x (sampleGramGate (S.image place) r) =
      MvPolynomial.eval (x ∘ place) (sampleGramGate S r) := by
  have hull : Lagrange.nodal (S.image place) x = Lagrange.nodal S (x ∘ place) := by
    rw [Lagrange.nodal_eq,Lagrange.nodal_eq,Finset.prod_image]
    · rfl
    · exact fun _ _ _ _ eq => place.injective eq
  have gram : sampleGram (S.image place) x r = sampleGram S (x ∘ place) r := by
    ext i j
    unfold sampleGram
    rw [hull]
  rw [sampleGramGate_eval,sampleGramGate_eval,gram]

/-- The mixed gate only uses the marked sample hull. Changing
any other clocks, including later receivers and fixed quadrature
pins, cannot change this evaluation. -/
theorem eval_sampleGramGate_congr_on {σ K : Type*} [DecidableEq σ] [Field K]
    (S : Finset σ) {x y : σ → K} (agree : ∀ i ∈ S, x i = y i) (r : ℕ) :
    MvPolynomial.eval x (sampleGramGate S r) = MvPolynomial.eval y (sampleGramGate S r) := by
  have hull : Lagrange.nodal S x = Lagrange.nodal S y := by
    rw [Lagrange.nodal_eq,Lagrange.nodal_eq]
    apply Finset.prod_congr rfl
    intro i hi
    rw [agree i hi]
  have gram : sampleGram S x r = sampleGram S y r := by
    ext i j
    unfold sampleGram
    rw [hull]
  rw [sampleGramGate_eval,sampleGramGate_eval,gram]

/-- Choose a birth's distinct clocks and pay its mixed banks without
specifying the eventual quadrature sites or their weights. Each
variable may have its own finite exclusion set, and at most all
*other* birth variables contribute to its pair count. -/
theorem exists_paid_birth_clocks_on_boxes
    {σ τ K : Type*} [LinearOrder σ] [WellFoundedGT σ] [Fintype σ] [Fintype τ] [Field K]
    {P : ℕ} (bank : τ → Finset σ) (r : τ → ℕ)
    (within : ∀ t, (bank t).card+2*r t+1≤P) (guard : (P.factorial : K) ≠ 0)
    (blocked : σ → Finset K) (clockBox : σ → Finset K)
    (clockPay : ∀ i, (∑ t : τ, if i∈bank t then r t+1 else 0) +
      (Fintype.card σ-1) + (blocked i).card < (clockBox i).card) :
    ∃ x : σ → K, (∀ i, x i∈clockBox i ∧ x i∉blocked i) ∧
      (∀ t, MvPolynomial.eval x (sampleGramGate (bank t) (r t)) ≠ 0) ∧ Function.Injective x := by
  classical
  let pairs : Finset (σ × σ) := Finset.univ.filter fun u => u.1<u.2
  let pins : Finset (σ × K) :=
    Finset.univ.biUnion fun i => ({i} : Finset σ).product (blocked i)
  have oriented (u : σ × σ) (here : u∈pairs) : u.1<u.2 := (Finset.mem_filter.mp here).2
  have pairWidth (i : σ) : (pairs.filter fun u => u.1=i).card ≤ Fintype.card σ-1 := by
    let row := ({i} : Finset σ).product (Finset.univ.erase i)
    have sub : pairs.filter (fun u => u.1=i) ⊆ row := by
      intro u hu
      obtain ⟨samePair,sameFirst⟩ := Finset.mem_filter.mp hu
      have order : i<u.2 := sameFirst ▸ oriented u samePair
      exact Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr sameFirst,Finset.mem_erase.mpr ⟨ne_of_gt order,Finset.mem_univ _⟩⟩
    exact (Finset.card_le_card sub).trans (by simp [row])
  have inPins (u : σ × K) : u∈pins ↔ u.2∈blocked u.1 := by
    constructor
    · intro hu
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨first,val⟩ := Finset.mem_product.mp hi
      rw [Finset.mem_singleton.mp first]
      exact val
    · intro hu
      exact Finset.mem_biUnion.mpr ⟨u.1,Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,hu⟩⟩
  have pinWidth (i : σ) : (pins.filter fun u => u.1=i).card ≤ (blocked i).card := by
    let row := ({i} : Finset σ).product (blocked i)
    have sub : pins.filter (fun u => u.1=i) ⊆ row := by
      intro u hu
      obtain ⟨here,first⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr first,first ▸ (inPins u).mp here⟩
    exact (Finset.card_le_card sub).trans (by simp [row])
  obtain ⟨x,hbox,hbank,hpair,hpin⟩ :=
    exists_paidGram_clocks_by_younger_charge bank r within guard pairs oriented pins clockBox
      (fun i => (Nat.add_le_add (Nat.add_le_add_left (pairWidth i) _) (pinWidth i)).trans_lt (clockPay i))
  have avoid (i : σ) : x i∉blocked i := by
    intro bad
    exact hpin (i,x i) ((inPins (i,x i)).mpr bad) rfl
  have xinj : Function.Injective x := by
    intro i j equal
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact hpair (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩) equal
    · exact hpair (j,i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩) equal.symm
  exact ⟨x,fun i => ⟨hbox i,avoid i⟩,hbank,xinj⟩

/-- With the actual clocks fixed, choose weights only. The designated
pin weights are kept nonzero, along with the scalar next-moment
defect. Neither fresh-clock gates nor lifetime data enter this step. -/
theorem exists_paid_chosen_birth_weights_on_box
    {σ κ K : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] [Field K]
    {p : ℕ} (fixed : κ → K) (x : σ → K)
    (fixedDistinct : Function.Injective fixed) (freshDistinct : Function.Injective x)
    (separated : ∀ i j, x j ≠ fixed i) (count : Fintype.card (κ ⊕ σ) = p+1)
    (selected : Finset (κ ⊕ σ)) (weightBox : Finset K) (weightPay : selected.card+1<weightBox.card) :
    Function.Injective (Sum.elim fixed x) ∧
      ∃ w : κ ⊕ σ → K, (∀ i∈selected, w i ≠ 0) ∧
        (∀ j<p, ∑ i, w i*(Sum.elim fixed x i)^j = 1/((j+1 : ℕ) : K)) ∧
        (∑ i, w i*(Sum.elim fixed x i)^p) ≠ 1/((p+1 : ℕ) : K) := by
  have inj : Function.Injective (Sum.elim fixed x) := by
    rintro (i|i) (j|j) same
    · exact congrArg Sum.inl (fixedDistinct same)
    · exact (separated i j same.symm).elim
    · exact (separated j i same).elim
    · exact congrArg Sum.inr (freshDistinct same)
  exact ⟨inj,exists_inverseIndex_affine_quadrature_selected_on_box
    _ inj count selected weightBox weightPay⟩

/-- One real new birth pays every scheduled bank on its fresh labels.
All older live values and future fixed pins may go in the forbidden
set, including those not used as current sites. The independent
affine rule then pays the actual current fixed-plus-fresh list. -/
theorem exists_paid_birth_coefficients_on_boxes
    {σ κ τ K : Type*} [LinearOrder σ] [WellFoundedGT σ] [Fintype σ] [Fintype κ]
    [DecidableEq κ] [Fintype τ] [Field K]
    {p P : ℕ} (bank : τ → Finset σ) (r : τ → ℕ)
    (within : ∀ t, (bank t).card+2*r t+1≤P) (guard : (P.factorial : K) ≠ 0)
    (fixed : κ → K) (fixedDistinct : Function.Injective fixed)
    (blocked : Finset K) (included : ∀ i, fixed i ∈ blocked)
    (count : Fintype.card (κ ⊕ σ) = p+1)
    (clockBox : σ → Finset K) (weightBox : Finset K)
    (clockPay : ∀ i, (∑ t : τ, if i∈bank t then r t+1 else 0) +
      Fintype.card σ + blocked.card < (clockBox i).card)
    (weightPay : p+2<weightBox.card) :
    ∃ x : σ → K, (∀ i, x i∈clockBox i ∧ x i∉blocked) ∧
      (∀ t, MvPolynomial.eval x (sampleGramGate (bank t) (r t)) ≠ 0) ∧
      Function.Injective (Sum.elim fixed x) ∧
      ∃ w : κ ⊕ σ → K, (∀ i, w i ≠ 0) ∧
        (∀ j<p, ∑ i, w i*(Sum.elim fixed x i)^j = 1/((j+1 : ℕ) : K)) ∧
        (∑ i, w i*(Sum.elim fixed x i)^p) ≠ 1/((p+1 : ℕ) : K) := by
  obtain ⟨x,avoid,gates,injective⟩ := exists_paid_birth_clocks_on_boxes bank r within guard
    (fun _ => blocked) clockBox (fun i => by
      have budget := clockPay i
      exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le _ _) _) _).trans_lt budget)
  obtain ⟨inj,w,live,low,top⟩ := exists_paid_chosen_birth_weights_on_box fixed x fixedDistinct
    injective (fun i j same => (avoid j).2 (same.symm ▸ included i)) count Finset.univ weightBox
    (by simpa only [Finset.card_univ,count] using weightPay)
  exact ⟨x,avoid,gates,inj,w,fun i => live i (Finset.mem_univ _),low,top⟩

end RKResearch.Certified.PaidClockWeightSchedule
