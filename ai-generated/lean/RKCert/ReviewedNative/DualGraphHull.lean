module
public import RKCert.ReviewedNative.CoordinateGraphHull

@[expose] public section
namespace RKResearch.Certified.FilteredStump

open RKResearch FiniteRootedTree CanonicalVisibility RKCert.LinearFiltration Module FilteredShift TreeStumpMinimal PrescribedTreeStump
open RKResearch.Certified.Graded.Reverse
open scoped Classical Matrix
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

/-- The joint reverse reach of a family of row functionals. The row
coefficients are obtained by the existing coordinate-dual equivalence. -/
def reverseReach (A : Matrix ι ι K) (W : Submodule K ((ι→K)→ₗ[K] K)) (i : ι) : Prop :=
  ∃ f∈W, Visible A (dotDual.symm f) i

theorem row_dotDual_symm (f : (ι→K)→ₗ[K] K) (v : ι→K) :
    Graded.row (dotDual.symm f) v=f v := by
  change dotDual (dotDual.symm f) v=f v
  rw [LinearEquiv.apply_symm_apply]

/-- Exact dual graph interpretation. Once low-order weights separate
coordinates, the coannihilator of the dual hull consists precisely of
vectors zero on the joint reverse reach of the seed. -/
theorem stumpOperatorHull_coannihilator_eq_supportedOn
    (A : Matrix ι ι K) (d : ℕ) (W : Submodule K ((ι→K)→ₗ[K] K))
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l) :
    (operatorHull (boundedStumpOperators (Graded.mat A) d) W).dualCoannihilator =
      supportedOn {i | ¬reverseReach A W i} := by
  let G := boundedStumpOperators (Graded.mat A) d
  let H := operatorHull G W
  let Z := supportedOn (K:=K) {i | ¬reverseReach A W i}
  have hz (v : ι→K) : v∈Z ↔ ∀ i,reverseReach A W i→v i=0 := by
    simp only [Z,mem_supportedOn,Set.mem_setOf_eq,not_not]
  have hmat (v : ι→K) (hv : v∈H.dualCoannihilator) :
      Graded.mat A v∈H.dualCoannihilator := by
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro f hf
    exact (Submodule.mem_dualCoannihilator v).mp hv _
      (operatorHull_invariant G W (E:=(Graded.mat A).dualMap) (Or.inl rfl) hf)
  have hmul (z v : ι→K) (hv : v∈H.dualCoannihilator) :
      z*v∈H.dualCoannihilator := by
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro f hf
    exact (Submodule.mem_dualCoannihilator v).mp hv _
      (boundedStumpHull_mul_mem A d W hsep z hf)
  change H.dualCoannihilator=Z
  apply le_antisymm
  · intro v hv
    apply (hz v).mpr
    rintro i ⟨f,hf,hi⟩
    let J : Ideal (ι→K) := {
      carrier := H.dualCoannihilator
      zero_mem' := H.dualCoannihilator.zero_mem
      add_mem' := H.dualCoannihilator.add_mem
      smul_mem' := hmul }
    have hJ : J ≤ invisibleIdeal A (dotDual.symm f) := by
      apply ideal_le_invisibleIdeal A (dotDual.symm f)
      · exact hmat
      · intro z hz
        rw [row_dotDual_symm]
        exact (Submodule.mem_dualCoannihilator z).mp hz _ (le_operatorHull G W hf)
    exact (mem_invisibleIdeal_iff _ _).mp (hJ hv) i hi
  · have hZW : W≤Z.dualAnnihilator := by
      intro f hf
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      rw [←row_dotDual_symm f v]
      apply invisible_readout_zero A (dotDual.symm f)
      apply (mem_invisible_iff_zero_on_visible _ _).mpr
      intro i hi
      exact (hz v).mp hv i ⟨f,hf,hi⟩
    have hZH : H≤Z.dualAnnihilator := by
      apply operatorHull_le_of_invariant G hZW
      intro E hE f hf
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      rcases hE with rfl|⟨t,ht,rfl⟩
      · change f (Graded.mat A v)=0
        apply (Submodule.mem_dualAnnihilator f).mp hf
        apply (hz _).mpr
        rintro i ⟨g,hg,hi⟩
        rw [Graded.mat_apply,Matrix.mulVec_apply_eq_sum]
        apply Finset.sum_eq_zero
        intro l _
        by_cases h : A i l=0
        · rw [h,zero_mul]
        · rw [(hz _).mp hv l ⟨g,hg,Visible.step h hi⟩,mul_zero]
      · change f (algebraWeight (Graded.mat A) t*v)=0
        apply (Submodule.mem_dualAnnihilator f).mp hf
        apply (hz _).mpr
        intro i hi
        change algebraWeight (Graded.mat A) t i*v i=0
        rw [(hz _).mp hv i hi,mul_zero]
    intro v hv
    exact (Submodule.mem_dualCoannihilator _).mpr (fun f hf=>
      (Submodule.mem_dualAnnihilator _).mp (hZH hf) _ hv)

/-- In particular, the dual rank is the exact cardinality of the joint
reverse reach, not just a sufficient support criterion for full rank. -/
theorem stumpOperatorHull_finrank_eq_card
    (A : Matrix ι ι K) (d : ℕ) (W : Submodule K ((ι→K)→ₗ[K] K))
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l) :
    finrank K (operatorHull (boundedStumpOperators (Graded.mat A) d) W) =
      Fintype.card {i // reverseReach A W i} := by
  let H := operatorHull (boundedStumpOperators (Graded.mat A) d) W
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq H
  have hc : finrank K H.dualCoannihilator=Nat.card {i // ¬reverseReach A W i} := by
    change finrank K (operatorHull (boundedStumpOperators (Graded.mat A) d) W).dualCoannihilator=_
    rw [stumpOperatorHull_coannihilator_eq_supportedOn A d W hsep,finrank_supportedOn]
    simp only [←Nat.card_eq_fintype_card]
    rfl
  rw [hc,Module.finrank_fintype_fun_eq_card] at h
  simp only [←Nat.card_eq_fintype_card] at h
  have hcomp := Fintype.card_subtype_compl (reverseReach A W)
  have hle := Fintype.card_le_of_injective (Subtype.val : {i // reverseReach A W i}→ι) Subtype.val_injective
  simp only [←Nat.card_eq_fintype_card] at hcomp hle
  change finrank K H=_
  rw [←Nat.card_eq_fintype_card]
  rw [hcomp] at h
  exact Nat.add_right_cancel (h.trans (Nat.add_sub_of_le hle).symm)

/-- The dual hull is full iff every coordinate is reverse-reachable
from the seed; individual output weights or seed support may vanish. -/
theorem stumpOperatorHull_top_iff_reverseReach
    (A : Matrix ι ι K) (d : ℕ) (W : Submodule K ((ι→K)→ₗ[K] K))
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l) :
    operatorHull (boundedStumpOperators (Graded.mat A) d) W=⊤ ↔
      ∀ i,reverseReach A W i := by
  let H := operatorHull (boundedStumpOperators (Graded.mat A) d) W
  have hc := stumpOperatorHull_coannihilator_eq_supportedOn A d W hsep
  constructor
  · intro ht i
    by_contra hi
    have he : (Pi.single i 1 : ι→K)∈supportedOn {i | ¬reverseReach A W i} := by
      apply mem_supportedOn.mpr
      intro l hl
      have hn : l≠i := fun h=>hl (h.symm ▸ hi)
      simp [hn]
    rw [←hc,ht,Submodule.dualCoannihilator_top,Submodule.mem_bot] at he
    exact (one_ne_zero : (1:K)≠0) (by simpa using congrFun he i)
  · intro hall
    have hb : H.dualCoannihilator=⊥ := by
      rw [hc]
      apply le_antisymm _ bot_le
      intro v hv
      change v=0
      funext i
      exact (mem_supportedOn.mp hv) i (fun h=>h (hall i))
    change H=⊤
    rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=H),hb,Submodule.dualAnnihilator_bot]

/-- Under coordinate separation, orthogonality of the two invariant hulls
is equivalent to absence of a path between their seed supports. -/
theorem paired_hull_orthogonal_iff_disjoint_reach
    (A : Matrix ι ι K) (d : ℕ) (U : Submodule K (ι→K))
    (W : Submodule K ((ι→K)→ₗ[K] K))
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l) :
    operatorHull (boundedDefectOperators A d) U ≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d) W).dualCoannihilator ↔
      ∀ i,forwardReach A U i→ ¬reverseReach A W i := by
  rw [defectOperatorHull_eq_supportedOn A d U hsep,
    stumpOperatorHull_coannihilator_eq_supportedOn A d W hsep]
  constructor
  · intro h i hf hr
    have hi : (Pi.single i 1 : ι→K)∈supportedOn {i | forwardReach A U i} := by
      apply mem_supportedOn.mpr
      intro l hl
      have hn : l≠i := fun e=>hl (e.symm ▸ hf)
      simp [hn]
    have hz := (mem_supportedOn.mp (h hi)) i (by simpa using hr)
    exact (one_ne_zero : (1:K)≠0) (by simpa using hz)
  · intro h v hv
    apply mem_supportedOn.mpr
    intro i hi
    exact (mem_supportedOn.mp hv) i (fun hf=>hi (h i hf))

/-- If a defect-to-stump path exists, neither hull may saturate within
the order budget. Both forward and reverse reach must have strictly
more coordinates than the corresponding seed rank plus the affordable
number of operator steps. -/
theorem paired_reach_rank_obstructions
    {A : Matrix ι ι K} {b : ι→K} {p j k d n : ℕ}
    (ho : HasOrder p A b) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+1≤p)
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l)
    (hpath : ∃ i,forwardReach A (Graded.zeroSpace A j) i ∧
        reverseReach A (stumpSpace (Graded.mat A) (Graded.row b) k) i) :
    finrank K (Graded.zeroSpace A j)+n <
      Fintype.card {i // forwardReach A (Graded.zeroSpace A j) i} ∧
    finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+n <
      Fintype.card {i // reverseReach A (stumpSpace (Graded.mat A) (Graded.row b) k) i} := by
  have hn : ¬(operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j) ≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)).dualCoannihilator) := by
    intro h
    obtain ⟨i,hf,hr⟩ := hpath
    exact (paired_hull_orthogonal_iff_disjoint_reach A d _ _ hsep).mp h i hf hr
  constructor
  · by_contra! h
    apply hn
    apply tableau_paired_hulls_orthogonal ho hd hp' hpay
    left
    rw [defectOperatorHull_finrank_eq_card A d _ hsep]
    exact h
  · by_contra! h
    apply hn
    apply tableau_paired_hulls_orthogonal ho hd hp' hpay
    right
    rw [stumpOperatorHull_finrank_eq_card A d _ hsep]
    exact h

/-- Dual effective rank against a coordinate-supported column space is
rank after restricting row functionals to those coordinates. -/
theorem effectiveRank_dual_supportedOn (W : Submodule K ((ι→K)→ₗ[K] K)) (S : Set ι) :
    effectiveRank W (supportedOn (K:=K) S).dualAnnihilator=
      finrank K (W.map (extendByZero (K:=K) S).dualMap) := by
  have hR : (extendByZero (K:=K) S).range=supportedOn (K:=K) S := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩ i hi
      change (if h : i∈S then w ⟨i,h⟩ else 0)=0
      simp [hi]
    · intro hv
      refine ⟨fun i=>v i.val,?_⟩
      funext i
      change (if h : i∈S then v i else 0)=v i
      by_cases hi : i∈S
      · simp [hi]
      · simp [hi,(mem_supportedOn.mp hv) i hi]
  have hk : (extendByZero (K:=K) S).dualMap.ker=(supportedOn (K:=K) S).dualAnnihilator := by
    ext f
    rw [LinearMap.mem_ker,Submodule.mem_dualAnnihilator,←hR]
    constructor
    · intro h _ hv
      obtain ⟨w,rfl⟩ := hv
      exact congrArg (fun g : (S→K)→ₗ[K] K=>g w) h
    · intro h
      apply LinearMap.ext
      intro v
      exact h _ ⟨v,rfl⟩
  rw [←hk,effectiveRank_eq_finrank_map]

/-- Only stages on both the forward and reverse reach sets can pay
the interaction rank budget. This is stronger than counting the two
reach sets separately, and only seed ranks visible to the other hull
are charged. -/
theorem paired_reach_intersection_rank_budget
    {A : Matrix ι ι K} {b : ι→K} {p j k d n m : ℕ}
    (ho : HasOrder p A b) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+m*d+1≤p)
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l)
    (hpath : ∃ i,forwardReach A (Graded.zeroSpace A j) i ∧
        reverseReach A (stumpSpace (Graded.mat A) (Graded.row b) k) i) :
    let U := Graded.zeroSpace A j
    let W := stumpSpace (Graded.mat A) (Graded.row b) k
    effectiveRank U (supportedOn {i | ¬reverseReach A W i})+
      effectiveRank W (supportedOn (K:=K) {i | forwardReach A U i}).dualAnnihilator+n+m≤
      Nat.card {i // forwardReach A U i ∧ reverseReach A W i} := by
  let U := Graded.zeroSpace A j
  let W := stumpSpace (Graded.mat A) (Graded.row b) k
  have hn : ¬(operatorHull (boundedDefectOperators A d) U ≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d) W).dualCoannihilator) := by
    intro h
    obtain ⟨i,hf,hr⟩ := hpath
    exact (paired_hull_orthogonal_iff_disjoint_reach A d U W hsep).mp h i hf hr
  have h := tableau_effective_paired_rank_budget ho hd hp' hpay hn
  dsimp only at h ⊢
  rw [defectOperatorHull_eq_supportedOn A d U hsep,
    stumpOperatorHull_coannihilator_eq_supportedOn A d W hsep] at h
  exact h.trans_eq (effectiveRank_supportedOn_inter {i | forwardReach A U i}
    {i | reverseReach A W i})

/-- The observable seed terms in the intersection bound can be
calculated by literal coordinate restriction of the original seeds. -/
theorem paired_reach_intersection_restriction_budget
    {A : Matrix ι ι K} {b : ι→K} {p j k d n m : ℕ}
    (ho : HasOrder p A b) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+m*d+1≤p)
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l)
    (hpath : ∃ i,forwardReach A (Graded.zeroSpace A j) i ∧
        reverseReach A (stumpSpace (Graded.mat A) (Graded.row b) k) i) :
    let U := Graded.zeroSpace A j
    let W := stumpSpace (Graded.mat A) (Graded.row b) k
    let S : Set ι := {i | forwardReach A U i}
    let T : Set ι := {i | reverseReach A W i}
    finrank K (U.map (SplitCoordinateAlgebra.restrictCoordinates (K:=K) T).toLinearMap)+
      finrank K (W.map (extendByZero (K:=K) S).dualMap)+n+m≤
      Nat.card {i // i∈S ∧ i∈T} := by
  have h := paired_reach_intersection_rank_budget ho hd hp' hpay hsep hpath
  dsimp only at h ⊢
  rw [←effectiveRank_supportedOn_compl,←effectiveRank_dual_supportedOn]
  exact h

/-- Every actual stump functional vanishes on the invisible ideal:
this removes a need to recompute its support for each stencil. -/
theorem stumpSpace_le_invisible_annihilator (A : Matrix ι ι K) (b : ι→K) (k : ℕ) :
    stumpSpace (Graded.mat A) (Graded.row b) k ≤ (invisible A b).dualAnnihilator := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hC,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro v hv
  induction C generalizing v with
  | hole => exact invisible_readout_zero A b hv
  | extension C ih =>
    exact ih (by
      change stumpCost C+1≤k at hC
      omega) _ (mat_mem_invisible A b hv)
  | rootedSum C t ih =>
    exact ih (by
      change stumpCost C+(t.order.val-1)≤k at hC
      omega) _ (mul_mem_invisible A b _ hv)

/-- The reverse reach of any paid stump space is exactly the set of
output-visible stages, regardless of its grade or seed rank. -/
theorem reverseReach_stumpSpace_iff_visible (A : Matrix ι ι K) (b : ι→K) (k : ℕ) (i : ι) :
    reverseReach A (stumpSpace (Graded.mat A) (Graded.row b) k) i ↔ Visible A b i := by
  constructor
  · rintro ⟨f,hf,hi⟩
    induction hi with
    | output i hn =>
      by_contra hno
      have hv : coordinate (K:=K) i∈invisible A b :=
        (coordinate_mem_invisibleIdeal_iff A b i).mpr hno
      have h := (Submodule.mem_dualAnnihilator f).mp
        (stumpSpace_le_invisible_annihilator A b k hf) _ hv
      rw [←row_dotDual_symm, row_coordinate] at h
      exact hn h
    | step he _ ih => exact Visible.step he ih
  · intro hi
    refine ⟨Graded.row b,read_mem_stumpSpace _ _ .hole (by change 0≤k;omega),?_⟩
    change Visible A (dotDual.symm (dotDual b)) i
    rwa [LinearEquiv.symm_apply_apply]

/-- The exact dimension of the dual operator hull of every paid stump
space is the number of graph-visible stages, not the number of
individually nonzero output weights or independently chosen stumps. -/
theorem stumpHull_finrank_eq_visible_count
    (A : Matrix ι ι K) (b : ι→K) (d k : ℕ)
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l) :
    finrank K (operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)) = Fintype.card {i // Visible A b i} := by
  rw [stumpOperatorHull_finrank_eq_card A d _ hsep]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (reverseReach_stumpSpace_iff_visible A b k))

theorem stumpHull_top_iff_visible
    (A : Matrix ι ι K) (b : ι→K) (d k : ℕ)
    (hsep : ∀ i l : ι, i≠l → ∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l) :
    operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)=⊤ ↔ ∀ i,Visible A b i := by
  rw [stumpOperatorHull_top_iff_reverseReach A d _ hsep]
  exact forall_congr' (reverseReach_stumpSpace_iff_visible A b k)

end
end RKResearch.Certified.FilteredStump
