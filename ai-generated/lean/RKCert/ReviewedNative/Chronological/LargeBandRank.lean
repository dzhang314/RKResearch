module

public import RKCert.ReviewedNative.Chronological.BandRank
import RKCert.ReviewedNative.Chronological.DisplacementCut
import RKCert.ReviewedNative.Chronological.LargeWindowDisplacement
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Matrix

/-- The one-gap cut spends one rank unit before the displacement estimate. -/
theorem compressedBand_rank_of_gap_width
    {K : Type*} [Field K] {d k g : ℕ}
    (hk : 0 < k) (hw : 4*k*k - 2*k + 1 ≤ d+1) (P : CompressedBand K d g) : k ≤ g := by
  by_contra hg
  have gk : g + 1 ≤ k := by omega
  have hwidth : LargeWindow.requiredWidth k (k - 1) 1 ≤ d+1 := by
    simpa only [LargeWindow.requiredWidth_one_gap hk] using hw
  have up : (1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix).rank ≤
      2*g+1 := P.bandDisplacement_rank
  rw [P.clockMatrix_eq_diagonal] at up
  have low := displacement_rank_of_packed_cuts (q := k - 1) (h := 1) hk hwidth
    P.bandTransport P.x (fun a ha => by
      have hgap := displacement_gap_cut_rank_add_one_le P.primitiveMatrix P.bandTransport
        P.primitiveMatrix_strict (⟨a, by omega⟩ : Fin (d+1))
      have hpay := hgap.trans P.bandPrimitive_rank
      omega)
  omega

/-- The one-gap degree used by the enhanced stage argument. -/
theorem compressedBand_gap_large_rank
    {K : Type*} [Field K] {k g : ℕ} (hk : 0 < k)
    (P : CompressedBand K (4*k*k - 2*k) g) : k ≤ g :=
  compressedBand_rank_of_gap_width hk le_rfl P

/-- A square compressed band of width at least four times k squared
needs defect budget at least k, over an arbitrary field. -/
theorem compressedBand_rank_of_width
    {K : Type*} [Field K] {d k g : ℕ}
    (hk : 0 < k) (hw : 4*k*k ≤ d+1) (P : CompressedBand K d g) : k ≤ g := by
  have hpos : 0 < 4*k*k := Nat.mul_pos (Nat.mul_pos (by decide) hk) hk
  exact compressedBand_rank_of_gap_width hk (by omega) P

/-- The large-window rank lemma at the stage argument's degree budget. -/
theorem compressedBand_large_rank
    {K : Type*} [Field K] {k g : ℕ} (hk : 0 < k)
    (P : CompressedBand K (4*k*k-1) g) : k ≤ g := by
  have hw : 0 < 4*k*k := Nat.mul_pos (Nat.mul_pos (by decide) hk) hk
  exact compressedBand_rank_of_width hk (by omega) P

/-- An adjacent window uses the common residual estimates and only weak
lower triangularity of the normalized, compressed primitive. -/
theorem residualBand_rank_of_weak_width
    {K : Type*} [Field K] {d k g : ℕ}
    (hk : 0 < k) (hw : 4*k*k ≤ d+1) (P : ResidualBand K d g)
    (weak : ∀ i j, i < j → P.B i j = 0) : k ≤ g := by
  exact weak_window_rank_jump hk hw (Matrix.of P.B) P.bandTransport P.x
    weak P.bandPrimitive_rank P.bandDisplacement_rank

end RKResearch.Certified.Graded.Chronological
