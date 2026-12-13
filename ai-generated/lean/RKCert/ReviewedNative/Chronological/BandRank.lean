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
  have hE : finrank K E ≤ 1 := by
    by_cases hz : C.col j₀ = 0
    · change finrank K (Submodule.span K {C.col j₀}) ≤ 1
      rw [Submodule.span_singleton_eq_bot.mpr hz, finrank_bot]
      decide
    · exact (finrank_span_singleton hz).le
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

/-- Rank of the primitive residual, without normalizing any clock. -/
theorem bandPrimitive_rank (P : ResidualBand K d g) :
    (1 - P.primitiveMatrix * P.bandTransport).rank ≤ g + 1 := by
  let H : Matrix (Fin (d+1)) (Fin (d+1)) K  := P.basisMatrix
  let B : Matrix (Fin (d+1)) (Fin (d+1)) K  := P.primitiveMatrix
  change (1 - B * P.bandTransport).rank ≤ _
  rw [← Matrix.rank_mul_eq_left_of_isUnit_det H (1 - B * P.bandTransport) P.h_det_isUnit]
  refine (rank_le_finrank_add_one_of_col_mem_except _ P.W 0 ?_).trans
    (Nat.add_le_add_right P.rank _)
  intro j hj
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ k =>
    change (((1 - P.primitiveMatrix * P.bandTransport) * P.basisMatrix).col
      k.succ) ∈ P.W
    rw [P.bandPrimitive_product]
    change ((H * bandProjection 0).col k.succ +
      ((H * bandUpShift d - B * H) * bandDownShift d).col k.succ) ∈ P.W
    have hz : (H * bandProjection 0).col k.succ = 0 := by
      rw [Matrix.col_mul_eq_mulVec_col, bandProjection_col]
      simp
    rw [hz, zero_add, Matrix.col_mul_eq_mulVec_col, bandDownShift_col_succ,
      Matrix.mulVec_single_one]
    change ((H * bandUpShift d).col k.castSucc - (B * H).col k.castSucc) ∈ P.W
    rw [Matrix.col_mul_eq_mulVec_col, bandUpShift_col_castSucc, Matrix.mulVec_single_one]
    exact P.primDefect k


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

/-- The column space of the displacement is bounded by two copies of
the shared defect space and one exceptional column. -/
theorem bandDisplacement_rank (P : ResidualBand K d g) :
    (1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix).rank ≤
      2*g + 1 := by
  let C := 1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix
  let V := P.W ⊔ P.W.map P.bandTransport.mulVecLin
  have hV : finrank K V ≤ 2*g := by
    have hs := Submodule.finrank_add_le_finrank_add_finrank P.W
      (P.W.map P.bandTransport.mulVecLin)
    have hm := Submodule.finrank_map_le P.bandTransport.mulVecLin P.W
    change finrank K V ≤ finrank K P.W + finrank K (P.W.map P.bandTransport.mulVecLin) at hs
    have hb := P.rank
    omega
  change C.rank ≤ _
  rw [← Matrix.rank_mul_eq_left_of_isUnit_det P.basisMatrix C P.h_det_isUnit]
  refine (rank_le_finrank_add_one_of_col_mem_except _ V (Fin.last d) ?_).trans
    (Nat.add_le_add_right hV _)
  intro j hj
  cases j using Fin.lastCases with
  | last => exact (hj rfl).elim
  | cast k =>
    change (((1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix) *
      P.basisMatrix).col k.castSucc) ∈ V
    rw [P.bandDisplacement_product]
    have hz : (((d+1 : ℕ) : K) •
        (P.basisMatrix * bandProjection (Fin.last d))).col k.castSucc = 0 := by
      change ((d+1 : ℕ) : K) • (P.basisMatrix * bandProjection (Fin.last d)).col
        k.castSucc = 0
      rw [Matrix.col_mul_eq_mulVec_col, bandProjection_col]
      simp
    change ((P.bandTransport * P.clockResidual - P.clockResidual * bandDownShift d).col
      k.castSucc + ((((d+1 : ℕ) : K) •
        (P.basisMatrix * bandProjection (Fin.last d))).col k.castSucc)) ∈ V
    rw [hz, add_zero]
    change ((P.bandTransport * P.clockResidual).col k.castSucc -
      (P.clockResidual * bandDownShift d).col k.castSucc) ∈ V
    apply V.sub_mem
    · apply Submodule.mem_sup_right
      rw [Matrix.col_mul_eq_mulVec_col]
      exact Submodule.mem_map_of_mem (P.clockResidual_col_mem k)
    · exact Submodule.mem_sup_left (P.clockResidual_mul_down_col_mem k.castSucc)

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
