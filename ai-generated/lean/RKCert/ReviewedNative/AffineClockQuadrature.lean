module

public import RKCert.ReviewedNative.PaidHullMoments
public import RKCert.ReviewedNative.PaidNodalQuadrature
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # An extra clock separates the weight choice from the clock gates -/

namespace RKResearch.Certified.AffineClockQuadrature

open Polynomial ParametricNodalMoments
open scoped Polynomial

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] {p : ℕ}

/-- Only designated weights are required to be nonzero. All
p+1 sites still participate in the real cardinal interpolation
and its independent top-moment adjustment. -/
theorem exists_affine_quadrature_selected_on_box
    (I : K[X] →ₗ[K] K) (c : σ → K) (distinct : Function.Injective c)
    (count : Fintype.card σ = p+1) (selected : Finset σ) (box : Finset K)
    (wide : selected.card+1 < box.card) :
    ∃ θ ∈ box, θ ≠ 0 ∧ ∃ w : σ → K, (∀ i ∈ selected, w i ≠ 0) ∧
      (∀ j<p, ∑ i, w i * c i^j = I (X^j)) ∧
      (∑ i, w i * c i^p) = I (X^p)+θ := by
  classical
  let nodes : Finset σ := Finset.univ
  let B := Lagrange.basis nodes c
  let a : σ → K := fun i => I (B i)
  let slope : σ → K := fun i => (B i).coeff p
  have hs (i : σ) : slope i ≠ 0 := by
    have degree : (B i).natDegree = p := by
      simpa only [B,nodes,Finset.card_univ,count,Nat.add_sub_cancel] using
        Lagrange.natDegree_basis distinct.injOn (Finset.mem_univ i)
    change (B i).coeff p ≠ 0
    rw [← degree]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (Lagrange.basis_ne_zero distinct.injOn (Finset.mem_univ i))
  let root : σ → K := fun i => -a i/slope i
  let forbidden := insert (0 : K) (selected.image root)
  have charge : forbidden.card ≤ selected.card+1 := by
    have image : (selected.image root).card ≤ selected.card := Finset.card_image_le
    exact (Finset.card_insert_le _ _).trans (by omega)
  have available : ¬ box ⊆ forbidden := fun gone =>
    (not_le_of_gt wide) ((Finset.card_le_card gone).trans charge)
  obtain ⟨θ,belongs,fresh⟩ := Finset.not_subset.mp available
  have moved : θ ≠ 0 := by
    intro still
    apply fresh
    rw [still]
    exact Finset.mem_insert_self _ _
  let I' : K[X] →ₗ[K] K := I + θ • lcoeff K p
  let w : σ → K := fun i => I' (B i)
  have wne (i : σ) (hi : i∈selected) : w i ≠ 0 := by
    intro zero
    have cancel : a i + θ*slope i = 0 := by
      simpa only [w,I',LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        lcoeff_apply,a,slope] using zero
    have eq : θ = root i := (eq_div_iff (hs i)).mpr <|
      (eq_neg_iff_add_eq_zero).mpr (by simpa only [add_comm] using cancel)
    exact fresh (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,hi,eq.symm⟩))
  have reads (j : ℕ) (span : j≤p) : (∑ i, w i*c i^j) = I' (X^j) := by
    have he := PaidNodalQuadrature.exact_below nodes c I' distinct.injOn (X^j) (by
      simpa only [natDegree_X_pow,nodes,Finset.card_univ,count] using Nat.lt_succ_of_le span)
    rw [PaidNodalQuadrature.quadr_apply] at he
    simpa only [eval_pow,eval_X] using he
  refine ⟨θ,belongs,moved,w,wne,fun j h => ?_,?_⟩
  · rw [reads j h.le]
    simp [I',Polynomial.coeff_X_pow,ne_of_gt h]
  · rw [reads p le_rfl]
    simp [I']

/-- Once the p+1 distinct sites are fixed, all lower moments remain
exact while the degree-p moment is adjusted. At most one value per
site would kill its weight, and zero would kill the desired adjustment. -/
theorem exists_affine_quadrature_on_box
    (I : K[X] →ₗ[K] K) (c : σ → K) (distinct : Function.Injective c)
    (count : Fintype.card σ = p+1) (box : Finset K) (wide : p+2 < box.card) :
    ∃ θ ∈ box, θ ≠ 0 ∧ ∃ w : σ → K, (∀ i, w i ≠ 0) ∧
      (∀ j<p, ∑ i, w i * c i^j = I (X^j)) ∧
      (∑ i, w i * c i^p) = I (X^p)+θ := by
  obtain ⟨θ,mem,moved,w,won,low,top⟩ :=
    exists_affine_quadrature_selected_on_box I c distinct count Finset.univ box
      (by simpa only [Finset.card_univ,count] using wide)
  exact ⟨θ,mem,moved,w,fun i => won i (Finset.mem_univ i),low,top⟩

/-- The standard inverse-index quadrature through p−1, with the actual
degree-p moment deliberately wrong. This chooses weights only; it
does not assert that a method exists without paying its lower denominators. -/
theorem exists_inverseIndex_affine_quadrature_selected_on_box
    (c : σ → K) (distinct : Function.Injective c)
    (count : Fintype.card σ = p+1) (selected : Finset σ) (box : Finset K)
    (wide : selected.card+1 < box.card) :
    ∃ w : σ → K, (∀ i ∈ selected, w i ≠ 0) ∧
      (∀ j<p, ∑ i, w i * c i^j = 1/((j+1 : ℕ) : K)) ∧
      (∑ i, w i * c i^p) ≠ 1/((p+1 : ℕ) : K) := by
  obtain ⟨θ,_,moved,w,wne,low,top⟩ :=
    exists_affine_quadrature_selected_on_box inverseIndexMass c distinct count selected box wide
  refine ⟨w,wne,?_,?_⟩
  · intro j hj
    simpa only [inverseIndexMass_X_pow] using low j hj
  · rw [top,inverseIndexMass_X_pow]
    intro h
    apply moved
    exact add_left_cancel (h.trans (add_zero _).symm)

/-- Requiring all weights is the full-selection specialization. -/
theorem exists_inverseIndex_affine_quadrature_on_box
    (c : σ → K) (distinct : Function.Injective c)
    (count : Fintype.card σ = p+1) (box : Finset K) (wide : p+2 < box.card) :
    ∃ w : σ → K, (∀ i, w i ≠ 0) ∧
      (∀ j<p, ∑ i, w i * c i^j = 1/((j+1 : ℕ) : K)) ∧
      (∑ i, w i * c i^p) ≠ 1/((p+1 : ℕ) : K) := by
  obtain ⟨w,won,low,top⟩ :=
    exists_inverseIndex_affine_quadrature_selected_on_box c distinct count Finset.univ box
      (by simpa only [Finset.card_univ,count] using wide)
  exact ⟨w,fun i => won i (Finset.mem_univ i),low,top⟩

end RKResearch.Certified.AffineClockQuadrature
