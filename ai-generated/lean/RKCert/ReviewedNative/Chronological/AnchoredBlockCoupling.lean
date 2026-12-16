module

public import RKCert.ReviewedNative.Chronological.AnchoredPhysicalBlock
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixErrorLift
import Mathlib.Tactic.Abel

public section

/-! # Detecting the head by the corrected full-block coupling

Subtract the lift of the head primitive error before reading the
new block. The supported terminal primitive kernel makes that
coupling injective modulo the block's own primitive image. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K : Type*} [Field K] {n b c : ℕ}

/-- If the corrected read is in the interval primitive's actual
range, the head kernel state lifts. No square-zero or rank
condition is needed on the interval primitive. -/
theorem coupled_range_has_lift_in_partition
    {I A J : Type*} (e : A ⊕ J ≃ I)
    (B : (I → K) →ₗ[K] (I → K)) (B₁ : (A → K) →ₗ[K] (A → K))
    (B₀ : (A → K) →ₗ[K] (J → K)) (L : (J → K) →ₗ[K] (J → K))
    (W : Submodule K (I → K)) (W₁ : Submodule K (A → K))
    (E : (A → K) →ₗ[K] (I → K)) (into : ∀ v, E v∈W) :
    let h := fun i => e (Sum.inl i)
    let f := fun i => e (Sum.inr i)
    let F := (LinearMap.funLeft K K f).comp E
    let C := B₀-F.comp B₁
    (∀ v, (B v) ∘ h=B₁ (v ∘ h)) →
    (∀ v, (B v) ∘ f=B₀ (v ∘ h)+L (v ∘ f)) →
    (∀ u∈W₁, E u ∘ h=u) →
    ∀ u∈(W₁.mkQ.comp B₁).ker, C u∈LinearMap.range L →
      ∃ w∈(W.mkQ.comp B).ker, w ∘ h=u := by
  intro h f F C head block sectionOn u hu pre
  have err : B₁ u∈W₁ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hu)
  obtain ⟨z,ez⟩ := pre
  let w := Sum.elim u (-z) ∘ e.symm
  have wh : w ∘ h=u := by
    funext i
    change Sum.elim u (-z) (e.symm (e (Sum.inl i)))=u i
    rw [Equiv.symm_apply_apply]
    rfl
  have wf : w ∘ f= -z := by
    funext i
    change Sum.elim u (-z) (e.symm (e (Sum.inr i)))=(-z) i
    rw [Equiv.symm_apply_apply]
    rfl
  have eqH : B w ∘ h=E (B₁ u) ∘ h := by rw [head,wh,sectionOn _ err]
  have eqF : B w ∘ f=E (B₁ u) ∘ f := by
    rw [block,wh,wf,map_neg,ez]
    rw [← sub_eq_add_neg]
    change B₀ u-(B₀ u-F (B₁ u))=F (B₁ u)
    exact sub_sub_cancel _ _
  have eq : B w=E (B₁ u) := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rcases j with j | j
    · exact congrFun eqH j
    · exact congrFun eqF j
  refine ⟨w,LinearMap.mem_ker.mpr ?_,wh⟩
  change W.mkQ (B w)=0
  rw [eq]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (into _)

/-- The exact corrected coupling kernel is the head read of the
full primitive kernel, for any literal partition with triangular
head read. The pivot-deleted partition is allowed. -/
theorem coupled_kernel_has_lift_in_partition
    {I A J : Type*} (e : A ⊕ J ≃ I)
    (B : (I → K) →ₗ[K] (I → K)) (B₁ : (A → K) →ₗ[K] (A → K))
    (B₀ : (A → K) →ₗ[K] (J → K)) (L : (J → K) →ₗ[K] (J → K))
    (W : Submodule K (I → K)) (W₁ : Submodule K (A → K))
    (E : (A → K) →ₗ[K] (I → K)) (into : ∀ v, E v∈W) :
    let h := fun i => e (Sum.inl i)
    let f := fun i => e (Sum.inr i)
    let F := (LinearMap.funLeft K K f).comp E
    let C := B₀-F.comp B₁
    (∀ v, (B v) ∘ h=B₁ (v ∘ h)) →
    (∀ v, (B v) ∘ f=B₀ (v ∘ h)+L (v ∘ f)) →
    (∀ u∈W₁, E u ∘ h=u) →
    L.ker=LinearMap.range L →
    ∀ u∈(W₁.mkQ.comp B₁).ker, u∈(L.comp C).ker →
      ∃ w∈(W.mkQ.comp B).ker, w ∘ h=u := by
  intro h f F C head block sectionOn full u hu hc
  exact coupled_range_has_lift_in_partition e B B₁ B₀ L W W₁ E into head block sectionOn u hu
    (full ▸ (show C u∈L.ker from LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hc)))

/-- Literal physical restriction of the range version of the
corrected coupling lift, for an arbitrary supported interval. -/
theorem physicalPrefix_coupled_range_has_lift
    (M : Matrix (Fin n) (Fin n) K) (lower : ∀ i j, i.val < j.val → M i j = 0)
    (W : Submodule K (Fin n → K)) (bc : b ≤ c) (b0 : 0 < b)
    (E : (PhysicalPrefix n b → K) →ₗ[K] (PhysicalPrefix n c → K))
    (into : ∀ w, E w ∈ prefixErrors W c)
    (sectionOn : ∀ u ∈ prefixErrors W b, physicalPrefixRestriction bc (E u) = u) :
    let h := physicalPrefixInclusion (n := n) bc
    let f := physicalIntervalInclusion (n := n) (c := c) b0
    let A := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let L := A.submatrix f f
    let A₀ := A.submatrix f h
    let A₁ := A.submatrix h h
    let F := E.toMatrix'.submatrix f id
    let C := A₀-F*A₁
    ∀ u ∈ (prefixPrimitive M W b).ker, C.mulVecLin u ∈ LinearMap.range L.mulVecLin →
      ∃ w ∈ (prefixPrimitive M W c).ker, physicalPrefixRestriction bc w = u := by
  classical
  intro h f A L A₀ A₁ F C u ku cu
  let e := physicalPrefixSplit (n := n) bc b0
  have eqF : F.mulVecLin=(LinearMap.funLeft K K f).comp E := by
    apply LinearMap.ext
    intro v
    funext i
    exact congrFun (LinearMap.toMatrix'_mulVec E v) (f i)
  have eqC : C.mulVecLin=A₀.mulVecLin-((LinearMap.funLeft K K f).comp E).comp A₁.mulVecLin := by
    apply LinearMap.ext
    intro v
    change (A₀-F*A₁) *ᵥ v=
      A₀ *ᵥ v-((LinearMap.funLeft K K f).comp E) (A₁ *ᵥ v)
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← eqF]
    rfl
  refine coupled_range_has_lift_in_partition e A.mulVecLin A₁.mulVecLin A₀.mulVecLin L.mulVecLin
    (prefixErrors W c) (prefixErrors W b) E into
    (fun v => physicalPrefix_mulVec_head bc b0 A (fun i j lt => lower i.val j.val lt) v)
    (fun v => funext (fun i => congrFun (physicalPrefix_mulVec_split bc b0 A v) (f i)))
    sectionOn u ku ?_
  change (A₀.mulVecLin-((LinearMap.funLeft K K f).comp E).comp A₁.mulVecLin) u ∈ LinearMap.range L.mulVecLin
  rwa [← eqC]

/-- A head state killed by the earlier primitive and corrected
coupling lifts into the actual later primitive kernel. This also
applies when the later kernel has some live head directions. -/
theorem physicalPrefix_coupled_kernel_has_lift
    (M : Matrix (Fin n) (Fin n) K) (lower : ∀ i j, i.val < j.val → M i j = 0)
    (W : Submodule K (Fin n → K)) (bc : b ≤ c) (b0 : 0 < b)
    (E : (PhysicalPrefix n b → K) →ₗ[K] (PhysicalPrefix n c → K))
    (into : ∀ w, E w ∈ prefixErrors W c)
    (sectionOn : ∀ u ∈ prefixErrors W b, physicalPrefixRestriction bc (E u) = u) :
    let h := physicalPrefixInclusion (n := n) bc
    let f := physicalIntervalInclusion (n := n) (c := c) b0
    let A := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let L := A.submatrix f f
    let A₀ := A.submatrix f h
    let A₁ := A.submatrix h h
    let F := E.toMatrix'.submatrix f id
    let C := A₀-F*A₁
    L.mulVecLin.ker = LinearMap.range L.mulVecLin →
    ∀ u ∈ (prefixPrimitive M W b).ker, u ∈ (L*C).mulVecLin.ker →
      ∃ w ∈ (prefixPrimitive M W c).ker, physicalPrefixRestriction bc w = u := by
  intro h f A L A₀ A₁ F C full u ku cu
  have ca : u ∈ (L.mulVecLin.comp C.mulVecLin).ker := by rwa [← Matrix.mulVecLin_mul]
  exact physicalPrefix_coupled_range_has_lift M lower W bc b0 E into sectionOn u ku
    (full ▸ (show C.mulVecLin u∈L.mulVecLin.ker from LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp ca)))

/-- If the terminal primitive kernel is entirely supported on the
new block, the corrected coupling detects the head primitive
kernel after applying the block primitive once more. -/
theorem physicalPrefix_supported_coupling_detect
    (M : Matrix (Fin n) (Fin n) K) (lower : ∀ i j, i.val < j.val → M i j = 0)
    (W : Submodule K (Fin n → K)) (bc : b ≤ c) (b0 : 0 < b)
    (E : (PhysicalPrefix n b → K) →ₗ[K] (PhysicalPrefix n c → K))
    (into : ∀ w, E w ∈ prefixErrors W c)
    (sectionOn : ∀ u ∈ prefixErrors W b, physicalPrefixRestriction bc (E u) = u)
    (support : ∀ w ∈ (prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion bc = 0) :
    let h := physicalPrefixInclusion (n := n) bc
    let f := physicalIntervalInclusion (n := n) (c := c) b0
    let A := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let L := A.submatrix f f
    let A₀ := A.submatrix f h
    let A₁ := A.submatrix h h
    let F := E.toMatrix'.submatrix f id
    let C := A₀-F*A₁
    L.mulVecLin.ker = LinearMap.range L.mulVecLin →
    Disjoint (prefixPrimitive M W b).ker (L*C).mulVecLin.ker := by
  intro h f A L A₀ A₁ F C full
  apply Submodule.disjoint_def.mpr
  intro u hu hc
  obtain ⟨w,hw,hr⟩ := physicalPrefix_coupled_kernel_has_lift M lower W bc b0 E into sectionOn full u hu hc
  exact hr.symm.trans (support w hw)

/-- On a supported interval the quotient of the corrected coupling
by the block primitive's range detects the whole earlier primitive
kernel. This is the one-degree form; full-width saturation is not
assumed. -/
theorem physicalPrefix_supported_quotient_coupling_detect
    (M : Matrix (Fin n) (Fin n) K) (lower : ∀ i j, i.val < j.val → M i j = 0)
    (W : Submodule K (Fin n → K)) (bc : b ≤ c) (b0 : 0 < b)
    (E : (PhysicalPrefix n b → K) →ₗ[K] (PhysicalPrefix n c → K))
    (into : ∀ w, E w ∈ prefixErrors W c)
    (sectionOn : ∀ u ∈ prefixErrors W b, physicalPrefixRestriction bc (E u) = u)
    (support : ∀ w ∈ (prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion bc = 0) :
    let h := physicalPrefixInclusion (n := n) bc
    let f := physicalIntervalInclusion (n := n) (c := c) b0
    let A := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let L := A.submatrix f f
    let A₀ := A.submatrix f h
    let A₁ := A.submatrix h h
    let F := E.toMatrix'.submatrix f id
    let C := A₀-F*A₁
    Disjoint (prefixPrimitive M W b).ker ((LinearMap.range L.mulVecLin).mkQ.comp C.mulVecLin).ker := by
  intro h f A L A₀ A₁ F C
  apply Submodule.disjoint_def.mpr
  intro u hu hc
  have mem : C.mulVecLin u∈LinearMap.range L.mulVecLin :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hc)
  obtain ⟨w,hw,hr⟩ := physicalPrefix_coupled_range_has_lift M lower W bc b0 E into sectionOn u hu mem
  exact hr.symm.trans (support w hw)

end RKResearch.Certified.Graded.Chronological
