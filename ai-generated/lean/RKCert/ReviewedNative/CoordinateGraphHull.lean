module
public import RKCert.ReviewedNative.PairedOperatorHull
public import RKCert.ReviewedNative.CanonicalVisiblePrune

@[expose] public section
namespace RKResearch.Certified.FilteredStump

open RKResearch FiniteRootedTree CanonicalVisibility RKCert.LinearFiltration Module
open scoped Classical Matrix
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

/-- Forward graph closure of the union of the supports of a seed space.
Use the existing reverse-visibility path predicate on the transpose. -/
def forwardReach (A : Matrix ι ι K) (U : Submodule K (ι→K)) (i : ι) : Prop :=
  ∃ v∈U, Visible A.transpose v i

def supportedOn (S : Set ι) : Submodule K (ι→K) where
  carrier := {v | ∀ i∉S, v i=0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  smul_mem' := by intro a x hx i hi; simp [hx i hi]

theorem mem_supportedOn {S : Set ι} {v : ι→K} :
    v∈supportedOn S ↔ ∀ i∉S,v i=0 := Iff.rfl

/-- A coordinate-supported subspace has precisely one dimension for every
coordinate in its support, including an empty support. -/
theorem finrank_supportedOn (S : Set ι) :
    finrank K (supportedOn (K:=K) S)=Fintype.card S := by
  let e : supportedOn (K:=K) S ≃ₗ[K] (S→K) :=
    { toFun := fun v i=>v.val i.val
      invFun := fun w=>⟨fun i=>if hi : i∈S then w ⟨i,hi⟩ else 0,by
        intro i hi; simp [hi]⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        by_cases hi : i∈S
        · simp [hi]
        · simp [hi,(mem_supportedOn.mp v.property) i hi]
      right_inv := by intro w; funext i; simp [i.property]
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card]

theorem restrictCoordinates_ker_supportedOn (T : Set ι) :
    (SplitCoordinateAlgebra.restrictCoordinates (K:=K) T).toLinearMap.ker=
      supportedOn (K:=K) Tᶜ := by
  ext v
  rw [LinearMap.mem_ker,mem_supportedOn]
  constructor
  · intro h i hi
    have ht : i∈T := by simpa using hi
    exact congrFun h ⟨i,ht⟩
  · intro h
    funext i
    exact h i.val (by simpa using i.property)

/-- Effective column rank against a coordinate-supported dual space is
ordinary coordinate restriction rank. -/
theorem effectiveRank_supportedOn_compl (U : Submodule K (ι→K)) (T : Set ι) :
    effectiveRank U (supportedOn (K:=K) Tᶜ)=
      finrank K (U.map (SplitCoordinateAlgebra.restrictCoordinates (K:=K) T).toLinearMap) := by
  rw [←restrictCoordinates_ker_supportedOn T,effectiveRank_eq_finrank_map]

/-- Restricting a coordinate-supported subspace to T retains precisely
the coordinates lying in both supports. -/
theorem effectiveRank_supportedOn_inter (S T : Set ι) :
    effectiveRank (supportedOn (K:=K) S) (supportedOn (K:=K) Tᶜ)=
      Nat.card {i : ι // i∈S ∧ i∈T} := by
  let R := (SplitCoordinateAlgebra.restrictCoordinates (K:=K) T).toLinearMap
  rw [effectiveRank_supportedOn_compl]
  have hm : (supportedOn (K:=K) S).map R=supportedOn {i : T | i.val∈S} := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩ i hi
      exact (mem_supportedOn.mp hw) i.val hi
    · intro hv
      let w : ι→K := fun i=>if ht : i∈T then v ⟨i,ht⟩ else 0
      refine ⟨w,?_,?_⟩
      · intro i hi
        by_cases ht : i∈T
        · simp [w,ht,(mem_supportedOn.mp hv) ⟨i,ht⟩ hi]
        · simp [w,ht]
      · funext i
        change (if ht : i.val∈T then v ⟨i.val,ht⟩ else 0)=v i
        simp [i.property]
  rw [hm,finrank_supportedOn,←Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact { toFun := fun i=>⟨i.val.val,⟨i.property,i.val.property⟩⟩
          invFun := fun i=>⟨⟨i.val,i.property.2⟩,i.property.1⟩
          left_inv := fun _=>rfl
          right_inv := fun _=>rfl }

/-- Multipliers preserving a forward subspace form a unital algebra.
This is the column-side version of the dual multiplier stabilizer. -/
def forwardMultiplierStabilizer (H : Submodule K (ι→K)) : Subalgebra K (ι→K) where
  carrier := {z | ∀ v∈H,z*v∈H}
  zero_mem' := by intro v hv; simpa using H.zero_mem
  one_mem' := by intro v hv; simpa using hv
  add_mem' := by intro x y hx hy v hv; rw [add_mul]; exact H.add_mem (hx v hv) (hy v hv)
  mul_mem' := by intro x y hx hy v hv; rw [mul_assoc]; exact hx _ (hy v hv)
  algebraMap_mem' := by intro a v hv; rw [←Algebra.smul_def]; exact H.smul_mem a hv

/-- Separating weights make an invariant forward hull an ideal of the
coordinate algebra, not merely a linear subspace. -/
theorem defectOperatorHull_mul_mem (A : Matrix ι ι K) (d : ℕ) (U : Submodule K (ι→K))
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l)
    (z : ι→K) {v : ι→K} (hv : v∈operatorHull (boundedDefectOperators A d) U) :
    z*v∈operatorHull (boundedDefectOperators A d) U := by
  let H := operatorHull (boundedDefectOperators A d) U
  let S := forwardMultiplierStabilizer H
  have hS : S=⊤ := by
    apply SplitCoordinateAlgebra.eq_top_of_separates
    intro i l hil
    obtain ⟨t,ht,hne⟩ := hsep i l hil
    refine ⟨⟨Φ t A,?_⟩,hne⟩
    intro w hw
    exact operatorHull_invariant _ _ (E:=LinearMap.mulLeft K (Φ t A))
      (Or.inr ⟨t,ht,rfl⟩) hw
  have hz : z∈S := by rw [hS];trivial
  exact hz v hv

private theorem single_mul (i : ι) (v : ι→K) :
    (Pi.single i 1 : ι→K)*v=v i • (Pi.single i 1 : ι→K) := by
  funext l
  by_cases h : l=i <;> simp [h]

/-- Exact graph characterization: once paid tree signatures separate
coordinates, the invariant forward hull is just the span of all
coordinates reachable from the seed by nonzero matrix entries. -/
theorem defectOperatorHull_eq_supportedOn (A : Matrix ι ι K) (d : ℕ)
    (U : Submodule K (ι→K))
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l) :
    operatorHull (boundedDefectOperators A d) U = supportedOn {i | forwardReach A U i} := by
  let H := operatorHull (boundedDefectOperators A d) U
  apply le_antisymm
  · apply operatorHull_le_of_invariant
    · intro v hv
      apply mem_supportedOn.mpr
      intro i hi
      by_contra hne
      exact hi ⟨v,hv,Visible.output i hne⟩
    · intro E hE v hv
      apply mem_supportedOn.mpr
      intro i hi
      rcases hE with rfl|⟨t,ht,rfl⟩
      · change (A*ᵥv) i=0
        rw [Matrix.mulVec_apply_eq_sum]
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl : forwardReach A U l
        · have hz : A i l=0 := by
            by_contra hn
            obtain ⟨w,hw,hr⟩ := hl
            exact hi ⟨w,hw,Visible.step hn hr⟩
          rw [hz,zero_mul]
        · rw [mem_supportedOn.mp hv l hl,mul_zero]
      · change Φ t A i * v i=0
        rw [mem_supportedOn.mp hv i hi,mul_zero]
  · have isolate (i : ι) (v : ι→K) (hv : v∈H) (hne : v i≠0) :
        (Pi.single i 1 : ι→K)∈H := by
      have h := defectOperatorHull_mul_mem A d U hsep (Pi.single i 1) hv
      rw [single_mul] at h
      have h' := H.smul_mem (v i)⁻¹ h
      rwa [smul_smul,inv_mul_cancel₀ hne,one_smul] at h'
    have hcoord (i : ι) (hi : forwardReach A U i) : (Pi.single i 1 : ι→K)∈H := by
      obtain ⟨v,hv,hr⟩ := hi
      induction hr with
      | output i hne => exact isolate i v (le_operatorHull _ _ hv) hne
      | @step i l edge _ ih =>
        have hm : Graded.mat A (Pi.single l 1)∈H :=
          operatorHull_invariant _ _ (E:=Graded.mat A) (Or.inl rfl) ih
        apply isolate i _ hm
        change (A*ᵥPi.single l 1) i≠0
        rw [Matrix.mulVec_single_one,Matrix.col_apply]
        exact edge
    intro v hv
    have hsum : v = ∑ i, v i • (Pi.single i 1 : ι→K) := by
      funext l
      rw [Finset.sum_apply,Finset.sum_eq_single l]
      · simp
      · intro i _ h; simp [h.symm]
      · simp
    rw [hsum]
    apply H.sum_mem
    intro i _
    by_cases hi : forwardReach A U i
    · exact H.smul_mem _ (hcoord i hi)
    · rw [mem_supportedOn.mp hv i hi,zero_smul]
      exact H.zero_mem

theorem defectOperatorHull_finrank_eq_card (A : Matrix ι ι K) (d : ℕ)
    (U : Submodule K (ι→K))
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l) :
    finrank K (operatorHull (boundedDefectOperators A d) U)=
      Fintype.card {i // forwardReach A U i} := by
  rw [defectOperatorHull_eq_supportedOn A d U hsep,finrank_supportedOn]
  exact Fintype.card_congr (Equiv.refl _)

/-- A paid saturation cannot contain an output-visible coordinate. This
requires only the forward hull to be saturated, and does not require the
output weights to be individually nonzero or the dual hull to be full.
Any selected subspace of the graded defects is sufficient. -/
theorem visible_defect_seed_rank_obstruction
    {A : Matrix ι ι K} {b : ι→K} {p j d n : ℕ} {U : Submodule K (ι→K)}
    (ho : HasOrder p A b) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+1≤p) (hU : U≤Graded.zeroSpace A j)
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l)
    (hvisible : ∃ v∈U, ∃ i, v i≠0 ∧ Visible A b i) :
    finrank K U+n < Fintype.card {i // forwardReach A U i} := by
  by_contra! hr
  rw [←defectOperatorHull_finrank_eq_card A d U hsep] at hr
  let H := operatorHull (boundedDefectOperators A d) U
  have hwords : H≤Graded.zeroSpace A (j+n*d) := by
    change operatorHull (boundedDefectOperators A d) U ≤ _
    rw [←wordSpace_eq_hull _ _ hr]
    refine le_trans (?_ : wordSpace (boundedDefectOperators A d) U n ≤
      wordSpace (boundedDefectOperators A d) (Graded.zeroSpace A j) n) ?_
    · apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,hG,u,hu,rfl⟩
      exact Submodule.subset_span ⟨w,hw,hG,u,hU hu,rfl⟩
    · apply wordSpace_le_paid _ (Graded.zeroSpace A) (fun _ _ h=>Graded.zeroSpace_mono A h)
      intro l hl E hE
      rw [Nat.add_mul,one_mul,←Nat.add_assoc]
      apply boundedDefectOperators_step ho hd _ hp' hE
      have hmul := Nat.mul_le_mul_right d (Nat.le_of_lt hl)
      omega
  let J : Ideal (ι→K) := {
    carrier := H
    zero_mem' := H.zero_mem
    add_mem' := H.add_mem
    smul_mem' := fun z v hv=>defectOperatorHull_mul_mem A d _ hsep z hv }
  have hJ : J ≤ invisibleIdeal A b := by
    apply ideal_le_invisibleIdeal
    · intro v hv
      exact operatorHull_invariant _ _ (E:=Graded.mat A) (Or.inl rfl) hv
    · intro v hv
      have h := homogeneousDefects_le_coannihilator (Graded.mat A) (Graded.row b)
        (p:=p) (j:=j+n*d) (k:=0)
        (by intro t ht; rw [algebraWeight_matrix,Graded.row_apply]; exact ho t ht)
        (by omega)
      rw [homogeneousDefects_matrix_eq] at h
      exact (Submodule.mem_dualCoannihilator v).mp (h (hwords hv)) _
        (read_mem_stumpSpace (Graded.mat A) (Graded.row b) .hole (by decide))
  obtain ⟨v,hv,i,hne,hvi⟩ := hvisible
  have hi : v∈invisibleIdeal A b := hJ (le_operatorHull _ _ hv)
  exact hne ((mem_invisibleIdeal_iff A b).mp hi i hvi)

theorem forwardReach_span_singleton_iff (A : Matrix ι ι K) (q : ι→K) (i : ι) :
    forwardReach A (K∙q) i ↔ Visible A.transpose q i := by
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    induction h with
    | output i hn =>
      apply Visible.output
      intro hq
      exact hn (by simp [hq])
    | step he _ ih => exact Visible.step he ih
  · intro h
    exact ⟨q,Submodule.mem_span_singleton_self q,h⟩

/-- The second stage-order defect is nonzero on an output-visible stage
of every explicit tableau of order at least two. Dead stages cannot
be responsible for this obstruction. -/
theorem explicit_c2_visible {p : ℕ}
    {A : Matrix ι ι K} {b : ι→K}
    (ho : HasOrder p A b) (hp : 2≤p) (level : ι→ℕ)
    (ha : ∀ i l,A i l≠0 → level l<level i) :
    ∃ i, monomialStageDefect A 1 i≠0 ∧ Visible A b i := by
  by_contra! hn
  have hz (n : ℕ) : ∀ i : ι,level i=n → Visible A b i → Graded.nodes A i=0 := by
    induction n using Nat.strong_induction_on
    rename_i n ih
    intro i hi hvi
    have hac : Graded.mat A (Graded.nodes A) i=0 := by
      rw [Graded.mat_apply,Matrix.mulVec_apply_eq_sum]
      apply Finset.sum_eq_zero
      intro l _
      by_cases h : A i l=0
      · rw [h,zero_mul]
      · have hlt : level l<n := hi ▸ ha i l h
        rw [ih (level l) hlt l rfl (Visible.step h hvi),mul_zero]
    have he : monomialStageDefect A 1 i=0 := by
      by_contra h
      exact hn i h hvi
    have he' : (2:K) * Graded.mat A (Graded.nodes A) i - (Graded.nodes A i)^2=0 := by
      simpa [monomialStageDefect,Graded.nodes,Graded.mat_apply] using he
    rw [hac,mul_zero,zero_sub,neg_eq_zero] at he'
    exact eq_zero_of_pow_eq_zero he'
  have h := ho.hasQuadratureOrder 1 (by omega)
  change (2:K)*(b ⬝ᵥ (Graded.nodes A)^1)=1 at h
  have hzero : b ⬝ᵥ (Graded.nodes A)^1=0 := by
    rw [pow_one,dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hbi : b i=0
    · rw [hbi,zero_mul]
    · rw [hz (level i) i rfl (Visible.output i hbi),mul_zero]
  rw [hzero,mul_zero] at h
  exact zero_ne_one h

/-- At least p-1 coordinates must lie downstream of the C(2) defect for
a distinct-clock explicit order-p tableau. The defect need not be nonzero
at the first active stage, and no full chain or full output support is
assumed. -/
theorem explicit_c2_descendants_bound {p : ℕ}
    {A : Matrix ι ι K} {b : ι→K}
    (ho : HasOrder p A b) (hp : 3≤p) (level : ι→ℕ)
    (ha : ∀ i l,A i l≠0 → level l<level i)
    (hsep : Function.Injective (Graded.nodes A)) :
    p-1 ≤ Fintype.card {i // Visible A.transpose (monomialStageDefect A 1) i} := by
  let q := monomialStageDefect A 1
  let U := K∙q
  have hU : U≤Graded.zeroSpace A 2 := by
    apply Submodule.span_le.mpr
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    rw [hv]
    exact Graded.monomialStageDefect_mem A 1
  obtain ⟨i,hqi,hvi⟩ := explicit_c2_visible ho (by omega) level ha
  have hq : q≠0 := by intro h; exact hqi (congrFun h i)
  have h := visible_defect_seed_rank_obstruction (U:=U) (j:=2) (d:=1) (n:=p-3)
    ho (by omega) (by omega) (by simp; omega) hU (by
      intro i l hil
      refine ⟨.leaf ◂ .leaf,by decide,?_⟩
      simpa [Φ,Graded.nodes] using (fun h=>hil (hsep h) : Graded.nodes A i≠Graded.nodes A l))
    ⟨q,Submodule.mem_span_singleton_self q,i,hqi,hvi⟩
  have hr : finrank K U=1 := finrank_span_singleton hq
  rw [hr] at h
  have hc : Fintype.card {i // forwardReach A U i} =
      Fintype.card {i // Visible A.transpose q i} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (forwardReach_span_singleton_iff A q)
  have hn : p-1 ≤ Fintype.card {i // forwardReach A U i} := by omega
  exact hn.trans hc.le

theorem pruned_nodes (A : Matrix ι ι K) (b : ι→K) :
    Graded.nodes (prunedMatrix A b)=pruneRestrict A b (Graded.nodes A) := by
  exact pruned_mulVec A b 1

theorem pruned_c2 (A : Matrix ι ι K) (b : ι→K) :
    monomialStageDefect (prunedMatrix A b) 1 =
      pruneRestrict A b (monomialStageDefect A 1) := by
  funext i
  simp only [monomialStageDefect, pow_one, pruneRestrict, Nat.reduceAdd, Nat.cast_ofNat]
  change (2:K)*(prunedMatrix A b *ᵥ Graded.nodes (prunedMatrix A b)) i -
    Graded.nodes (prunedMatrix A b) i ^ 2 =
    (2:K)*(A *ᵥ Graded.nodes A) i.val - Graded.nodes A i.val ^ 2
  rw [pruned_nodes,pruned_mulVec]
  rfl

/-- At least p-1 stages must be both downstream of a nonzero C(2) defect
and upstream of the output. Removing dead stages first gives the exact
observable graph version of the descendant bound. -/
theorem explicit_c2_live_descendants_bound {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasOrder p A b) (hp : 3≤p) (ha : ∀ i l,i≤l → A i l=0)
    (hsep : Function.Injective (Graded.nodes A)) :
    p-1 ≤ Fintype.card {i // Visible A.transpose (monomialStageDefect A 1) i ∧ Visible A b i} := by
  let B := prunedMatrix A b
  let b' := prunedWeight A b
  have ho' : HasOrder p B b' := (pruned_hasOrder_iff A b p).mpr ho
  have hsep' : Function.Injective (Graded.nodes B) := by
    intro i l h
    apply Subtype.ext
    apply hsep
    change Graded.nodes (prunedMatrix A b) i=Graded.nodes (prunedMatrix A b) l at h
    rw [pruned_nodes] at h
    exact h
  have h := explicit_c2_descendants_bound ho' hp (fun i=>i.val.val) (by
    intro i l hne
    by_contra! hn
    apply hne
    exact ha i.val l.val hn) hsep'
  have transfer (i : VisibleIndex A b)
      (hi : Visible B.transpose (monomialStageDefect B 1) i) :
      Visible A.transpose (monomialStageDefect A 1) i.val := by
    induction hi with
    | output i hn =>
      apply Visible.output
      rwa [pruned_c2] at hn
    | step e _ ih => exact Visible.step e ih
  let f : {i // Visible B.transpose (monomialStageDefect B 1) i} →
      {i // Visible A.transpose (monomialStageDefect A 1) i ∧ Visible A b i} :=
    fun i=>⟨i.val.val,transfer i.val i.property,(mem_visibleSet A b i.val.val).mp i.val.property⟩
  exact h.trans (Fintype.card_le_of_injective f (by
    intro i l he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : {i // Visible A.transpose (monomialStageDefect A 1) i ∧ Visible A b i}=>x.val) he))

end
end RKResearch.Certified.FilteredStump
