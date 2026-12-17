module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

open Matrix

namespace RKResearch.Certified.TriangularDiagonal

/-- On an invariant finite-dimensional subspace, the image is its intersection
with the range if the kernel and range of the ambient map are disjoint. -/
theorem map_eq_inf_range_of_disjoint
    {K X : Type*} [DivisionRing K] [AddCommGroup X] [Module K X]
    (f : X →ₗ[K] X) (E : Submodule K X) [FiniteDimensional K E]
    (hE : ∀ x ∈ E, f x ∈ E) (hd : Disjoint f.ker f.range) :
    E.map f = E ⊓ f.range := by
  let P := E ⊓ f.range
  have hp : ∀ x ∈ P, f x ∈ P := fun x hx => ⟨hE x hx.1, ⟨x, rfl⟩⟩
  have hi : Set.InjOn f (P : Set X) :=
    LinearMap.injOn_of_disjoint_ker (show (P : Set X) ⊆ (f.range : Set X) from fun _ hx => hx.2) hd.symm
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hE x hx, ⟨x, rfl⟩⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (LinearMap.injOn_iff_surjOn hp).mp hi hy
    exact ⟨x, hx.1, rfl⟩

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

private theorem mulVec_at_first (M : Matrix ι ι K) (hM : M.IsLowerTriangular)
    (v : ι → K) (i : ι) (hprev : ∀ j < i, v j = 0) :
    (M *ᵥ v) i = M i i * v i := by
  classical
  change ∑ j, M i j * v j = M i i * v i
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => (h (Finset.mem_univ i)).elim)
  rcases lt_or_gt_of_ne hji with hl | hg
  · rw [hprev j hl, mul_zero]
  · have hz : M i j = 0 := hM hg
    rw [hz, zero_mul]

private theorem det_unit (M : Matrix ι ι K) (hM : M.IsLowerTriangular)
    (hd : ∀ i, M i i ≠ 0) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero, M.det_of_isLowerTriangular hM, Finset.prod_ne_zero_iff]
  exact fun i _ => hd i

private theorem recover_diagonal (M : Matrix ι ι K) (g : ι → K) (hm : IsUnit M.det) :
    M * (M⁻¹ * diagonal g) = diagonal g := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hm, one_mul]

private theorem recover_mulVec (M : Matrix ι ι K) (g : ι → K) (hm : IsUnit M.det)
    (x : ι → K) : M *ᵥ (M⁻¹ * diagonal g).toLin' x = diagonal g *ᵥ x := by
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, recover_diagonal M g hm]

/-- The first nonzero coordinate of a vector in the range of `M⁻¹G`
has nonzero diagonal coefficient in `G`. -/
theorem diagonal_ne_zero_at_first
    (M : Matrix ι ι K) (hM : M.IsLowerTriangular) (hd : ∀ i, M i i ≠ 0) (g : ι → K)
    {v : ι → K} (hv : v ∈ (M⁻¹ * diagonal g).toLin'.range)
    (i : ι) (hvi : v i ≠ 0) (hprev : ∀ j < i, v j = 0) : g i ≠ 0 := by
  intro hg
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hv
  have h := congrFun (recover_mulVec M g (det_unit M hM hd) u) i
  rw [hu, mulVec_at_first M hM v i hprev, Matrix.mulVec_diagonal, hg, zero_mul] at h
  exact (mul_ne_zero (hd i) hvi) h

/-- Zero is semisimple for `M⁻¹G`: its kernel and range are disjoint. -/
theorem disjoint_ker_range (M : Matrix ι ι K) (hM : M.IsLowerTriangular)
    (hd : ∀ i, M i i ≠ 0) (g : ι → K) :
    Disjoint (M⁻¹ * diagonal g).toLin'.ker (M⁻¹ * diagonal g).toLin'.range := by
  classical
  let F := (M⁻¹ * diagonal g).toLin'
  change Disjoint F.ker F.range
  rw [Submodule.disjoint_def]
  intro v hvk hvr
  by_contra hv
  let S := Finset.univ.filter fun j => v j ≠ 0
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    simpa only [funext_iff, Pi.zero_apply, not_forall] using hv
  have hs : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S id hs
  have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hprev (j : ι) (hji : j < i) : v j = 0 := by
    by_contra hj
    exact (not_le_of_gt hji) (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
  have hgi := diagonal_ne_zero_at_first M hM hd g hvr i hvi hprev
  have hh := congrFun (recover_mulVec M g (det_unit M hM hd) v) i
  rw [LinearMap.mem_ker.mp hvk, Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec_diagonal] at hh
  exact (mul_ne_zero hgi hvi) hh.symm

/-- For an `M⁻¹G`-invariant subspace, intersecting its image under `M`
with the range of diagonal `G` gives its image under `G`. -/
theorem map_inter_range_eq_diagonal_map
    (M : Matrix ι ι K) (hM : M.IsLowerTriangular) (hd : ∀ i, M i i ≠ 0) (g : ι → K)
    (E : Submodule K (ι → K))
    (hE : ∀ x ∈ E, (M⁻¹ * diagonal g).toLin' x ∈ E) :
    E.map M.toLin' ⊓ (diagonal g).toLin'.range = E.map (diagonal g).toLin' := by
  let F := (M⁻¹ * diagonal g).toLin'
  have hcomp : M.toLin'.comp F = (diagonal g).toLin' := by
    dsimp [F]
    rw [← Matrix.toLin'_mul, recover_diagonal M g (det_unit M hM hd)]
  have hi : Function.Injective M.toLin' :=
    Matrix.mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (det_unit M hM hd))
  rw [← hcomp, LinearMap.range_comp, ← Submodule.map_inf M.toLin' hi,
    ← map_eq_inf_range_of_disjoint F E hE (disjoint_ker_range M hM hd g),
    Submodule.map_comp]

end RKResearch.Certified.TriangularDiagonal
