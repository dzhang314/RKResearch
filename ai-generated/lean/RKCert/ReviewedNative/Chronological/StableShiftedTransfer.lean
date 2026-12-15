module

public import RKCert.ReviewedNative.Chronological.ShiftedStartFlag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Basic

public section

/-! # Removing the dead space from a fixed shifted-start space -/

namespace RKResearch.Certified.Graded.Chronological

open Module

variable {F V U : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] {σ : F →+* F} [RingHomSurjective σ]

private theorem finrank_semilinear_read (A : V →ₛₗ[σ] U) (R : Submodule F V)
    (visible : Disjoint R A.ker) : finrank F R = finrank F (R.map A) := by
  let E := (A.domRestrict R).codRestrict (R.map A) fun v => Submodule.mem_map_of_mem v.property
  have hinj : Function.Injective E := by
    intro u v eq
    apply Subtype.ext
    exact (LinearMap.disjoint_ker_iff_injOn.mp visible) u.property v.property (congrArg Subtype.val eq)
  have hsurj : Function.Surjective E := by
    rintro ⟨u,hu⟩
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hu
    exact ⟨⟨v,hv⟩, Subtype.ext rfl⟩
  let e : R ≃+ R.map A := AddEquiv.ofBijective E.toAddMonoidHom ⟨hinj,hsurj⟩
  have h := lift_rank_eq_of_equiv_equiv σ e ⟨σ.injective,σ.surjective⟩
    (fun r v => map_smulₛₗ E r v)
  simpa only [Module.finrank, Cardinal.toNat_lift] using congrArg Cardinal.toNat h

/-- Once the start space is fixed, the preimage of its predecessor
image under the semilinear successor read is a nonzero complement
to the dead space. Both reads are injective on this complement
and have exactly the same image. -/
theorem stable_shifted_moving_complement [FiniteDimensional F V]
    (A : V →ₛₗ[σ] U) (T : V →ₗ[F] U) (S H : Submodule F V)
    (live : H < S) (dead : S ⊓ T.ker = H) (ready : S.map T ≤ S.map A)
    (visible : Disjoint S A.ker) (no_pred : Disjoint (S.map T) (H.map A)) :
    ∃ R : Submodule F V, R ≠ ⊥ ∧ Disjoint H R ∧ H ⊔ R = S ∧
      Disjoint R T.ker ∧ Disjoint R A.ker ∧ R.map A = R.map T := by
  let R := S ⊓ (S.map T).comap A
  have hr : R ≤ S := inf_le_left
  have image : R.map A = S.map T := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact hv.2
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp (ready hu)
      exact ⟨v,⟨hv,hu⟩,rfl⟩
  have read_R : Disjoint R A.ker := visible.mono_left hr
  have apart : Disjoint H R := by
    apply Submodule.disjoint_def.mpr
    intro v hv hr'
    have hit : A v ∈ S.map T := hr'.2
    have dead : A v ∈ H.map A := Submodule.mem_map_of_mem hv
    have z := Submodule.disjoint_def.mp no_pred _ hit dead
    exact Submodule.disjoint_def.mp visible v (live.le hv) (LinearMap.mem_ker.mpr z)
  have rank_R := finrank_semilinear_read A R read_R
  rw [image] at rank_R
  have rank_S := (T.domRestrict S).finrank_range_add_finrank_ker
  have ker : (T.domRestrict S).ker = H.comap S.subtype := by
    apply Submodule.ext
    intro v
    change T v = 0 ↔ (v : V) ∈ H
    rw [← dead]
    exact ⟨fun h => ⟨v.property, LinearMap.mem_ker.mpr h⟩,fun h => LinearMap.mem_ker.mp h.2⟩
  rw [LinearMap.range_domRestrict,ker,(Submodule.comapSubtypeEquivOfLe live.le).finrank_eq] at rank_S
  have rank_sum := H.finrank_sup_add_finrank_inf_eq R
  rw [apart.eq_bot,finrank_bot,add_zero,rank_R,add_comm,rank_S] at rank_sum
  have cover : H ⊔ R = S := Submodule.eq_of_le_of_finrank_le (sup_le live.le hr) rank_sum.ge
  have notzero : R ≠ ⊥ := by
    intro z
    apply live.ne
    rwa [z,sup_bot_eq] at cover
  have read_T : Disjoint R T.ker := by
    apply Submodule.disjoint_def.mpr
    intro v hv ht
    have h : v ∈ H := dead ▸ (show v ∈ S ⊓ T.ker from ⟨hr hv,ht⟩)
    exact Submodule.disjoint_def.mp apart v h hv
  have dead_image : H.map T = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨v,hv,rfl⟩
    have h : v ∈ S ⊓ T.ker := dead.symm ▸ hv
    exact (Submodule.mem_bot F).mpr (LinearMap.mem_ker.mp h.2)
  rw [← cover,Submodule.map_sup,dead_image,bot_sup_eq] at image
  exact ⟨R,notzero,apart,cover,read_T,read_R,image⟩

/-- Two injective reads of the same moving subspace, with equal
images, give an invertible transition in the common frame. The
transition is semilinear for the inverse scalar automorphism. -/
theorem shifted_transfer_equiv_of_equal_read_images
    {σ' : F →+* F} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (A : V →ₛₗ[σ] U) (T : V →ₗ[F] U) (R : Submodule F V)
    (ha : Disjoint R A.ker) (ht : Disjoint R T.ker) (same : R.map A = R.map T) :
    ∃ E : R ≃ₛₗ[σ'] R, ∀ v : R, A (E v) = T v := by
  let S := R.map T
  let a : R →ₛₗ[σ] S := (A.domRestrict R).codRestrict S fun v => by
    change A (v : V) ∈ R.map T
    rw [← same]
    exact Submodule.mem_map_of_mem v.property
  let b : R →ₗ[F] S := (T.domRestrict R).codRestrict S fun v => Submodule.mem_map_of_mem v.property
  have ainj : Function.Injective a := by
    intro x y e
    apply Subtype.ext
    exact (LinearMap.disjoint_ker_iff_injOn.mp ha) x.property y.property (congrArg Subtype.val e)
  have binj : Function.Injective b := by
    intro x y e
    apply Subtype.ext
    exact (LinearMap.disjoint_ker_iff_injOn.mp ht) x.property y.property (congrArg Subtype.val e)
  have asurj : Function.Surjective a := by
    intro v
    have h : (v : U) ∈ R.map A := by rw [same]; exact v.property
    obtain ⟨x,hx,e⟩ := Submodule.mem_map.mp h
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  have bsurj : Function.Surjective b := by
    intro v
    obtain ⟨x,hx,e⟩ := Submodule.mem_map.mp v.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  let ea := LinearEquiv.ofBijective a ⟨ainj,asurj⟩
  let eb := LinearEquiv.ofBijective b ⟨binj,bsurj⟩
  refine ⟨eb.trans ea.symm, fun v => ?_⟩
  have e := ea.apply_symm_apply (eb v)
  exact congrArg Subtype.val e

end RKResearch.Certified.Graded.Chronological
