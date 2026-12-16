module

public import RKCert.ReviewedNative.ComplementaryCut

public section

/-! # The actual Volterra budgets survive a field embedding -/

namespace RKResearch.Certified.Graded

open Matrix Module

private theorem square_rank_map {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Field L]
    (f : K →+* L) (M : Matrix ι ι K) : (M.map f).rank = M.rank := by
  classical
  obtain ⟨V,U,e,v,u,h⟩ := M.exists_rank_normal_form
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal] at h
  let d : Fin M.rank ⊕ Fin (Fintype.card ι-M.rank) → K := Sum.elim 1 0
  change V*M*U=(diagonal d).submatrix e e at h
  have uv (B : Matrix ι ι K) (unit : IsUnit B) : IsUnit (B.map f).det := by
    change IsUnit (f.mapMatrix B).det
    rw [← f.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det B).mp unit).map f
  have hm : (V.map f)*(M.map f)*(U.map f) = ((diagonal d).map f).submatrix e e := by
    have x := congrArg (fun B : Matrix ι ι K => B.map f) h
    simpa only [Matrix.map_mul, Matrix.submatrix_map] using x
  calc
    (M.map f).rank = ((V.map f)*(M.map f)*(U.map f)).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (uv U u),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (uv V v)]
    _ = ((diagonal d).map f).rank := by rw [hm, Matrix.rank_submatrix]
    _ = (diagonal d).rank := by
      rw [Matrix.diagonal_map (map_zero f), Matrix.rank_diagonal, Matrix.rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by
        change f (d i) ≠ 0 ↔ d i ≠ 0
        rw [← map_zero f, f.injective.ne_iff]))
    _ = M.rank := by
      rw [← Matrix.rank_submatrix (diagonal d) e e, ← h,
        Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det U).mp u),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det V).mp v)]

private abbrev volterraMatrix {K : Type*} [Field K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) :=
  diagonal (nodes A)*A-A*diagonal (nodes A)-A*A

private theorem volterraMatrix_map {K L : Type*} [Field K] [Field L] {s : ℕ}
    (f : K →+* L) (A : Matrix (Fin s) (Fin s) K) :
    volterraMatrix (A.map f) = (volterraMatrix A).map f := by
  have clock : nodes (A.map f)=f ∘ nodes A := by
    funext i
    simp [nodes, Matrix.mulVec_apply_eq_sum, map_sum]
  simp only [volterraMatrix, Matrix.map_sub f (map_sub f), Matrix.map_mul,
    Matrix.diagonal_map (map_zero f), clock, Function.comp_def]

private theorem volterra_eq_mulVecLin {K : Type*} [Field K] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) K) : volterra A=(volterraMatrix A).mulVecLin :=
  LinearMap.ext (volterra_apply_eq_mulVec A)

/-- Base change preserves the actual Volterra nullity and both
principal-square ranks at every original-stage cut. -/
theorem volterra_rank_budgets_map {K L : Type*} [Field K] [Field L] {s : ℕ}
    (f : K →+* L) (A : Matrix (Fin s) (Fin s) K) :
    finrank L (volterra (A.map f)).ker = finrank K (volterra A).ker ∧
      ∀ t, volterraCutSquareRank (A.map f) t = volterraCutSquareRank A t := by
  classical
  constructor
  · rw [volterra_eq_mulVecLin, volterra_eq_mulVecLin, volterraMatrix_map f A]
    have a := ((volterraMatrix A).map f).mulVecLin.finrank_range_add_finrank_ker
    have b := (volterraMatrix A).mulVecLin.finrank_range_add_finrank_ker
    change ((volterraMatrix A).map f).rank + _ = _ at a
    change (volterraMatrix A).rank + _ = _ at b
    rw [square_rank_map f] at a
    simp only [finrank_fintype_fun_eq_card] at a b
    exact Nat.add_left_cancel (a.trans b.symm)
  · intro t
    let M := volterraMatrix A
    let I (i : Fin s) := i.val<t
    change (((volterraMatrix (A.map f))*(volterraMatrix (A.map f))).toBlock I I).rank +
        (((volterraMatrix (A.map f))*(volterraMatrix (A.map f))).toBlock (fun i => ¬ I i) (fun i => ¬ I i)).rank =
      ((M*M).toBlock I I).rank + ((M*M).toBlock (fun i => ¬ I i) (fun i => ¬ I i)).rank
    rw [volterraMatrix_map f A, ← Matrix.map_mul]
    change (((M*M).toBlock I I).map f).rank +
      (((M*M).toBlock (fun i => ¬ I i) (fun i => ¬ I i)).map f).rank = _
    rw [square_rank_map f, square_rank_map f]

end RKResearch.Certified.Graded
