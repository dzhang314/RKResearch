module

public import RKCert.ReviewedNative.Chronological.Band
public import Mathlib.LinearAlgebra.Matrix.Rank
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K]

/-- Rank control by a submodule containing every column except a designated one. -/
theorem rank_le_finrank_add_one_of_col_mem_except {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n K) (W : Submodule K (m → K)) (j₀ : n)
    (h : ∀ j, j ≠ j₀ → C.col j ∈ W) :
    C.rank ≤ finrank K W + 1 := by
  let E := Submodule.span K {C.col j₀}
  have hE : finrank K E ≤ 1 := finrank_span_le_card ({C.col j₀} : Set (m → K))
  have hle : Submodule.span K (Set.range C.col) ≤ W ⊔ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = j₀
    · subst j
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (h j hj)
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_add_le_finrank_add_finrank W E).trans (Nat.add_le_add_left hE _))

/-- Downward divided-power shift, with a zero first column. -/
def bandDownShift (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  fun i j => Fin.cases (0 : Fin (d+1) → K) (fun j => Pi.single j.castSucc 1) j i

/-- Unweighted upward shift, with a zero last column. -/
def bandUpShift (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  fun i j => Fin.lastCases (0 : Fin (d+1) → K) (fun j => Pi.single j.succ 1) j i

/-- Upward clock shift, with the divided-power multiplier on each column. -/
def bandClockShift (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  fun i j => Fin.lastCases (0 : Fin (d+1) → K)
    (fun j => Pi.single j.succ ((j.val + 1 : ℕ) : K)) j i

/-- Coordinate projection. -/
def bandProjection {d : ℕ} (i : Fin (d+1)) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  Matrix.diagonal (Pi.single i 1)

@[simp] theorem bandDownShift_col_zero (d : ℕ) : (bandDownShift (K:=K) d).col 0 = 0 := by
  ext i
  simp [bandDownShift, Matrix.col_apply]

@[simp] theorem bandDownShift_col_succ {d : ℕ} (j : Fin d) :
    (bandDownShift (K:=K) d).col j.succ = Pi.single j.castSucc 1 := by
  ext i
  simp [bandDownShift, Matrix.col_apply]

@[simp] theorem bandUpShift_col_castSucc {d : ℕ} (j : Fin d) :
    (bandUpShift (K:=K) d).col j.castSucc = Pi.single j.succ 1 := by
  ext i
  simp [bandUpShift, Matrix.col_apply]

@[simp] theorem bandClockShift_col_castSucc {d : ℕ} (j : Fin d) :
    (bandClockShift (K:=K) d).col j.castSucc = Pi.single j.succ ((j.val + 1 : ℕ) : K) := by
  ext i
  simp [bandClockShift, Matrix.col_apply]

@[simp] theorem bandClockShift_col_last (d : ℕ) :
    (bandClockShift (K:=K) d).col (Fin.last d) = 0 := by
  ext i
  simp [bandClockShift, Matrix.col_apply]

private theorem bandOne_col {d : ℕ} (j : Fin (d+1)) :
    (1 : Matrix (Fin (d+1)) (Fin (d+1)) K).col j = Pi.single j 1 := by
  rw [← Matrix.diagonal_one, Matrix.col_diagonal]

private theorem bandProjection_col {d : ℕ} (i j : Fin (d+1)) :
    (bandProjection (K:=K) i).col j = Pi.single j (Pi.single i 1 j) := by
  rw [bandProjection, Matrix.col_diagonal]

/-- The right inverse relation removes exactly the first coordinate. -/
theorem bandUpShift_mul_bandDownShift (d : ℕ) :
    bandUpShift (K:=K) d * bandDownShift d = 1 - bandProjection (0 : Fin (d+1)) := by
  let N : Matrix (Fin (d+1)) (Fin (d+1)) K := 1 - bandProjection 0
  have hc (j : Fin (d+1)) :
      (bandUpShift (K:=K) d * bandDownShift d).col j = N.col j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Matrix.col_mul_eq_mulVec_col, bandDownShift_col_zero, Matrix.mulVec_zero]
      change 0 = (1 : Matrix (Fin (d+1)) (Fin (d+1)) K).col 0 -
        (bandProjection (0 : Fin (d+1))).col 0
      rw [bandOne_col, bandProjection_col]
      simp
    · rw [Matrix.col_mul_eq_mulVec_col, bandDownShift_col_succ, Matrix.mulVec_single_one,
        bandUpShift_col_castSucc]
      change _ = (1 : Matrix (Fin (d+1)) (Fin (d+1)) K).col k.succ -
        (bandProjection (0 : Fin (d+1))).col k.succ
      rw [bandOne_col, bandProjection_col]
      simp
  exact Matrix.ext fun i j => congrFun (hc j) i

private theorem bandClockShift_mul_bandDownShift_col {d : ℕ} (j : Fin (d+1)) :
    (bandClockShift (K:=K) d * bandDownShift d).col j = Pi.single j (j.val : K) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Matrix.col_mul_eq_mulVec_col]
  · simp [Matrix.col_mul_eq_mulVec_col]

private theorem bandDownShift_mul_bandClockShift_col_castSucc {d : ℕ} (j : Fin d) :
    (bandDownShift (K:=K) d * bandClockShift d).col j.castSucc =
      Pi.single j.castSucc ((j.val + 1 : ℕ) : K) := by
  rw [Matrix.col_mul_eq_mulVec_col, bandClockShift_col_castSucc, Matrix.mulVec_single,
    bandDownShift_col_succ]
  ext i
  simp +contextual [Pi.single_apply, Pi.smul_apply]

/-- Clock/down commutator with the exact last-column correction.
This is an identity over every field, with no restriction on the cast of d+1. -/
theorem bandDownShift_clock_commutator (d : ℕ) :
    bandDownShift (K:=K) d * bandClockShift d - bandClockShift d * bandDownShift d =
      1 - ((d+1 : ℕ) : K) • bandProjection (Fin.last d) := by
  let N : Matrix (Fin (d+1)) (Fin (d+1)) K :=
    1 - ((d+1 : ℕ) : K) • bandProjection (Fin.last d)
  have hc (j : Fin (d+1)) :
      (bandDownShift (K:=K) d * bandClockShift d - bandClockShift d * bandDownShift d).col j =
        N.col j := by
    change (bandDownShift (K:=K) d * bandClockShift d).col j -
      (bandClockShift (K:=K) d * bandDownShift d).col j =
      (1 : Matrix (Fin (d+1)) (Fin (d+1)) K).col j -
        ((d+1 : ℕ) : K) • (bandProjection (Fin.last d)).col j
    rw [bandClockShift_mul_bandDownShift_col, bandOne_col, bandProjection_col]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Matrix.col_mul_eq_mulVec_col, bandClockShift_col_last, Matrix.mulVec_zero]
      ext i
      by_cases hi : i = Fin.last d
      · simp [hi, Nat.cast_add]
      · simp [hi]
    · rw [bandDownShift_mul_bandClockShift_col_castSucc]
      ext i
      by_cases hi : i = k.castSucc
      · simp [hi, Fin.castSucc_ne_last k, Nat.cast_add]
      · simp [hi]
  exact Matrix.ext fun i j => congrFun (hc j) i


namespace ResidualBand

variable {d g : ℕ}

/-- Matrix of the band's divided-power columns. -/
def basisMatrix (P : ResidualBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  Matrix.of P.h

/-- Matrix of the compressed primitive, before imposing triangularity. -/
@[expose] def primitiveMatrix (P : ResidualBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  Matrix.of P.B

/-- The downward shift transported from divided-power columns to stages. -/
def bandTransport (P : ResidualBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  P.basisMatrix * bandDownShift d * P.basisMatrix⁻¹

theorem h_det_isUnit (P : ResidualBand K d g) : IsUnit P.basisMatrix.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.vecMul_injective_iff_isUnit.mp
    (Matrix.vecMul_injective_iff.mpr
      (show LinearIndependent K P.basisMatrix.row from P.independent)))

theorem bandTransport_mul_h (P : ResidualBand K d g) :
    P.bandTransport * P.basisMatrix = P.basisMatrix * bandDownShift d :=
  Matrix.nonsing_inv_mul_cancel_right _ _ P.h_det_isUnit

/-- The primitive residual of the transported band has one exceptional
column in addition to the shared defect space. -/
theorem bandPrimitive_product (P : ResidualBand K d g) :
    (1 - P.primitiveMatrix * P.bandTransport) * P.basisMatrix =
      P.basisMatrix * bandProjection 0 +
        (P.basisMatrix * bandUpShift d - P.primitiveMatrix * P.basisMatrix) *
          bandDownShift d := by
  let H : Matrix (Fin (d+1)) (Fin (d+1)) K  := P.basisMatrix
  let B : Matrix (Fin (d+1)) (Fin (d+1)) K  := P.primitiveMatrix
  change (1 - B * P.bandTransport) * H =
    H * bandProjection 0 + (H * bandUpShift d - B * H) * bandDownShift d
  calc
    (1 - B * P.bandTransport) * H = H - (B * H) * bandDownShift d := by
      rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc B P.bandTransport H,
        P.bandTransport_mul_h, ← Matrix.mul_assoc]
    _ = _ := by
      rw [sub_mul, Matrix.mul_assoc H, bandUpShift_mul_bandDownShift, mul_sub, Matrix.mul_one]
      abel

/-- Test an image on the divided-power basis. -/
private theorem range_le_of_basis_cols (P : ResidualBand K d g)
    (C : Matrix (Fin (d+1)) (Fin (d+1)) K) (V : Submodule K (Stages K (d+1)))
    (cols : ∀ j, (C * P.basisMatrix).col j ∈ V) :
    LinearMap.range C.mulVecLin ≤ V := by
  have h : LinearMap.range (C * P.basisMatrix).mulVecLin ≤ V := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact cols j)
  rw [← Matrix.mul_nonsing_inv_cancel_right P.basisMatrix C P.h_det_isUnit,
    Matrix.mulVecLin_mul]
  exact (LinearMap.range_comp_le_range _ _).trans h

/-- The same space pays for the primitive and every augmented cut. -/
@[expose] def primitiveSpace (P : ResidualBand K d g) : Submodule K (Stages K (d+1)) :=
  P.W ⊔ K ∙ P.basisMatrix.col 0

theorem primitiveSpace_rank (P : ResidualBand K d g) : finrank K P.primitiveSpace ≤ g + 1 := by
  have h : finrank K (K ∙ P.basisMatrix.col 0) ≤ 1 :=
    finrank_span_le_card ({P.basisMatrix.col 0} : Set (Stages K (d+1)))
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add P.rank h)

theorem bandPrimitive_range (P : ResidualBand K d g) :
    LinearMap.range (1 - P.primitiveMatrix * P.bandTransport).mulVecLin ≤ P.primitiveSpace := by
  apply P.range_le_of_basis_cols
  intro j
  rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc, P.bandTransport_mul_h]
  change P.basisMatrix.col j - P.primitiveMatrix *ᵥ
    (P.basisMatrix * bandDownShift d).col j ∈ P.primitiveSpace
  rw [Matrix.col_mul_eq_mulVec_col]
  cases j using Fin.cases with
  | zero =>
    rw [bandDownShift_col_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  | succ k =>
    rw [bandDownShift_col_succ, Matrix.mulVec_single_one]
    exact Submodule.mem_sup_left (P.primDefect k)

theorem bandPrimitive_mem (P : ResidualBand K d g) (y : Stages K (d+1)) :
    y - P.primitiveMatrix.mulVecLin (P.bandTransport.mulVecLin y) ∈ P.primitiveSpace := by
  have h := P.bandPrimitive_range (LinearMap.mem_range_self _ y)
  simpa only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec] using h

/-- Rank of the primitive residual, without normalizing any clock. -/
theorem bandPrimitive_rank (P : ResidualBand K d g) :
    (1 - P.primitiveMatrix * P.bandTransport).rank ≤ g + 1 :=
  (Submodule.finrank_mono P.bandPrimitive_range).trans P.primitiveSpace_rank

/-- The diagonal clock operator in the stage coordinates. -/
@[expose] def clockMatrix (P : ResidualBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  Matrix.diagonal P.x

/-- The clock residual in the divided-power basis. -/
def clockResidual (P : ResidualBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  P.basisMatrix * bandClockShift d - P.clockMatrix * P.basisMatrix

theorem clockResidual_col_mem (P : ResidualBand K d g) (j : Fin d) :
    P.clockResidual.col j.castSucc ∈ P.W := by
  change (P.basisMatrix * bandClockShift d - P.clockMatrix * P.basisMatrix).col
    j.castSucc ∈ P.W
  change ((P.basisMatrix * bandClockShift d).col j.castSucc -
    (P.clockMatrix * P.basisMatrix).col j.castSucc) ∈ P.W
  rw [Matrix.col_mul_eq_mulVec_col, bandClockShift_col_castSucc, Matrix.mulVec_single,
    Matrix.col_mul_eq_mulVec_col]
  change (MulOpposite.op (((j.val+1 : ℕ) : K)) • P.basisMatrix.col j.succ -
    Matrix.diagonal P.x *ᵥ P.basisMatrix.col j.castSucc) ∈ P.W
  have eq : MulOpposite.op (((j.val+1 : ℕ) : K)) • P.basisMatrix.col j.succ -
      Matrix.diagonal P.x *ᵥ P.basisMatrix.col j.castSucc =
      (fun i => ((j.val+1 : ℕ) : K) * P.h i j.succ - P.x i * P.h i j.castSucc) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, op_smul_eq_mul,
      Matrix.col_apply, basisMatrix, Matrix.of_apply]
    rw [mul_comm (P.h i j.succ)]
  rw [eq]
  exact P.clockDefect j

theorem clockResidual_mul_down_col_mem (P : ResidualBand K d g) (j : Fin (d+1)) :
    (P.clockResidual * bandDownShift d).col j ∈ P.W := by
  cases j using Fin.cases with
  | zero =>
    rw [Matrix.col_mul_eq_mulVec_col, bandDownShift_col_zero, Matrix.mulVec_zero]
    exact P.W.zero_mem
  | succ k =>
    rw [Matrix.col_mul_eq_mulVec_col, bandDownShift_col_succ, Matrix.mulVec_single_one]
    exact P.clockResidual_col_mem k

/-- Exact transported commutator with the same last-column correction. -/
theorem bandDisplacement_product (P : ResidualBand K d g) :
    (1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix) *
      P.basisMatrix =
      P.bandTransport * P.clockResidual - P.clockResidual * bandDownShift d +
        ((d+1 : ℕ) : K) • (P.basisMatrix * bandProjection (Fin.last d)) := by
  let H := P.basisMatrix
  let T := P.bandTransport
  let X := P.clockMatrix
  let D := bandDownShift (K:=K) d
  let M := bandClockShift (K:=K) d
  let R := P.clockResidual
  let E := bandProjection (K:=K) (Fin.last d)
  have hTH : T * H = H * D := P.bandTransport_mul_h
  change (1 + X * T - T * X) * H = T * R - R * D + ((d+1 : ℕ) : K) • (H * E)
  calc
    (1 + X * T - T * X) * H = H + X * (H * D) - T * (X * H) := by
      rw [sub_mul, add_mul, Matrix.one_mul, Matrix.mul_assoc X T H, hTH, Matrix.mul_assoc T X H]
    _ = H * (D * M - M * D) + X * (H * D) - T * (X * H) +
          ((d+1 : ℕ) : K) • (H * E) := by
      change _ = H * (bandDownShift d * bandClockShift d - bandClockShift d * bandDownShift d) +
        X * (H * D) - T * (X * H) + ((d+1 : ℕ) : K) • (H * E)
      rw [bandDownShift_clock_commutator]
      change _ = H * (1 - ((d+1 : ℕ) : K) • E) +
        X * (H * D) - T * (X * H) + ((d+1 : ℕ) : K) • (H * E)
      rw [mul_sub, Matrix.mul_one, Matrix.mul_smul]
      abel
    _ = _ := by
      change _ = T * (H * M - X * H) - (H * M - X * H) * D +
        ((d+1 : ℕ) : K) • (H * E)
      rw [mul_sub, sub_mul, mul_sub, ← Matrix.mul_assoc T H M, hTH]
      simp only [Matrix.mul_assoc]
      abel

/-- Separate the shared clock error from the transported, corrected column.
The old rank bound and the augmented-cut bound use different target spaces. -/
private theorem bandDisplacement_col_mem (P : ResidualBand K d g)
    (j : Fin (d+1)) (U : Submodule K (Stages K (d+1)))
    (lift : P.bandTransport.mulVecLin (P.clockResidual.col j) +
      ((d+1 : ℕ) : K) • (P.basisMatrix * bandProjection (Fin.last d)).col j ∈ U) :
    ((1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix) *
      P.basisMatrix).col j ∈ P.W ⊔ U := by
  rw [P.bandDisplacement_product]
  change P.bandTransport.mulVecLin (P.clockResidual.col j) -
    (P.clockResidual * bandDownShift d).col j +
    ((d+1 : ℕ) : K) • (P.basisMatrix * bandProjection (Fin.last d)).col j ∈ P.W ⊔ U
  rw [sub_add_eq_add_sub]
  exact (P.W ⊔ U).sub_mem (Submodule.mem_sup_right lift)
    (Submodule.mem_sup_left (P.clockResidual_mul_down_col_mem j))

/-- One more paid column puts the entire displacement in W + B⁻¹(S).
The top scalar need not be a unit. -/
theorem bandDisplacement_range (P : ResidualBand K d g)
    (top : P.TopPaid) :
    LinearMap.range (1 + P.clockMatrix * P.bandTransport -
      P.bandTransport * P.clockMatrix).mulVecLin ≤
        P.W ⊔ P.primitiveSpace.comap P.primitiveMatrix.mulVecLin := by
  apply P.range_le_of_basis_cols
  intro j
  apply P.bandDisplacement_col_mem
  have paid : P.clockResidual.col j + P.primitiveMatrix.mulVecLin
      (((d+1 : ℕ) : K) • (P.basisMatrix * bandProjection (Fin.last d)).col j) ∈ P.W := by
    rw [Matrix.col_mul_eq_mulVec_col, bandProjection_col]
    cases j using Fin.lastCases with
    | cast k => simpa using P.clockResidual_col_mem k
    | last =>
      rw [Pi.single_eq_same, Matrix.mulVec_single_one, map_smul]
      change (P.basisMatrix * bandClockShift d).col (Fin.last d) -
        (P.clockMatrix * P.basisMatrix).col (Fin.last d) +
        ((d+1 : ℕ) : K) • (P.primitiveMatrix *ᵥ P.basisMatrix.col (Fin.last d)) ∈ P.W
      rw [Matrix.col_mul_eq_mulVec_col, bandClockShift_col_last, Matrix.mulVec_zero,
        zero_sub, add_comm (-_), ← sub_eq_add_neg, Matrix.col_mul_eq_mulVec_col]
      have diag (v : Stages K (d+1)) : P.clockMatrix *ᵥ v = P.x * v :=
        funext (Matrix.mulVec_diagonal P.x v)
      rw [diag]
      exact top
  have h := P.primitiveSpace.sub_mem (Submodule.mem_sup_left paid)
    (P.bandPrimitive_mem (P.clockResidual.col j))
  have eq (a b c : Stages K (d+1)) : a + b - (a - c) = c + b := by abel
  rw [eq] at h
  rw [Submodule.mem_comap, map_add]
  exact h

/-- The column space of the displacement is bounded by two copies of
the shared defect space and one exceptional column. -/
theorem bandDisplacement_rank (P : ResidualBand K d g) :
    (1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix).rank ≤
      2*g + 1 := by
  let C := 1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix
  let V := P.W ⊔ P.W.map P.bandTransport.mulVecLin
  have hV : finrank K V ≤ 2*g := by
    rw [two_mul]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add P.rank ((Submodule.finrank_map_le _ _).trans P.rank))
  change C.rank ≤ _
  rw [← Matrix.rank_mul_eq_left_of_isUnit_det P.basisMatrix C P.h_det_isUnit]
  refine (rank_le_finrank_add_one_of_col_mem_except _ V (Fin.last d) ?_).trans
    (Nat.add_le_add_right hV _)
  intro j hj
  cases j using Fin.lastCases with
  | last => exact (hj rfl).elim
  | cast k =>
    refine P.bandDisplacement_col_mem k.castSucc (P.W.map P.bandTransport.mulVecLin) ?_
    have hz : (P.basisMatrix * bandProjection (Fin.last d)).col k.castSucc = 0 := by
      rw [Matrix.col_mul_eq_mulVec_col, bandProjection_col]
      simp
    rw [hz, smul_zero, add_zero]
    exact Submodule.mem_map_of_mem (P.clockResidual_col_mem k)

end ResidualBand

namespace CompressedBand

variable {d g : ℕ}

-- These compatibility views preserve the original strict API. The shared
-- proofs are the ones above, not new strict-only product or rank arguments.

def basisMatrix (P : CompressedBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  P.toResidualBand.basisMatrix

def primitiveMatrix (P : CompressedBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  P.toResidualBand.primitiveMatrix

theorem primitiveMatrix_strict (P : CompressedBand K d g) :
    ∀ i j, i ≤ j → P.primitiveMatrix i j = 0 := P.strict

def bandTransport (P : CompressedBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  P.toResidualBand.bandTransport

theorem h_det_isUnit (P : CompressedBand K d g) : IsUnit P.basisMatrix.det :=
  P.toResidualBand.h_det_isUnit

theorem bandTransport_mul_h (P : CompressedBand K d g) :
    P.bandTransport * P.basisMatrix = P.basisMatrix * bandDownShift d :=
  P.toResidualBand.bandTransport_mul_h

theorem bandPrimitive_product (P : CompressedBand K d g) :
    (1 - P.primitiveMatrix * P.bandTransport) * P.basisMatrix =
      P.basisMatrix * bandProjection 0 +
        (P.basisMatrix * bandUpShift d - P.primitiveMatrix * P.basisMatrix) *
          bandDownShift d :=
  P.toResidualBand.bandPrimitive_product

theorem bandPrimitive_rank (P : CompressedBand K d g) :
    (1 - P.primitiveMatrix * P.bandTransport).rank ≤ g + 1 :=
  P.toResidualBand.bandPrimitive_rank

@[expose] def clockMatrix (P : CompressedBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  P.toResidualBand.clockMatrix

theorem clockMatrix_eq_diagonal (P : CompressedBand K d g) :
    P.clockMatrix = Matrix.diagonal P.x := rfl

def clockResidual (P : CompressedBand K d g) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  P.toResidualBand.clockResidual

theorem clockResidual_col_mem (P : CompressedBand K d g) (j : Fin d) :
    P.clockResidual.col j.castSucc ∈ P.W :=
  P.toResidualBand.clockResidual_col_mem j

theorem clockResidual_mul_down_col_mem (P : CompressedBand K d g) (j : Fin (d+1)) :
    (P.clockResidual * bandDownShift d).col j ∈ P.W :=
  P.toResidualBand.clockResidual_mul_down_col_mem j

theorem bandDisplacement_product (P : CompressedBand K d g) :
    (1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix) *
      P.basisMatrix =
      P.bandTransport * P.clockResidual - P.clockResidual * bandDownShift d +
        ((d+1 : ℕ) : K) • (P.basisMatrix * bandProjection (Fin.last d)) :=
  P.toResidualBand.bandDisplacement_product

theorem bandDisplacement_rank (P : CompressedBand K d g) :
    (1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix).rank ≤
      2*g + 1 :=
  P.toResidualBand.bandDisplacement_rank

end CompressedBand

end

end RKResearch.Certified.Graded.Chronological
