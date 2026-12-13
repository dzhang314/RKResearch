module

public import RKCert.ReviewedNative.Chronological.BandRank
import RKCert.ReviewedNative.Chronological.DisplacementCut
import RKCert.ReviewedNative.Chronological.LargeWindowDisplacement
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Matrix

/-- A square compressed band of width at least four times k squared
needs defect budget at least k, over an arbitrary field. -/
theorem compressedBand_rank_of_width
    {K : Type*} [Field K] {d k g : ℕ}
    (hk : 0 < k) (hw : 4*k*k ≤ d+1) (P : CompressedBand K d g) : k ≤ g := by
  by_contra hg
  have gk : g + 1 ≤ k := by omega
  have up : (1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix).rank ≤
      2*g+1 := P.bandDisplacement_rank
  rw [P.clockMatrix_eq_diagonal] at up
  have low := displacement_rank_of_upper_cuts hk hw P.bandTransport P.x
    (fun a => (displacement_upper_cut_rank_le P.primitiveMatrix P.bandTransport
      P.primitiveMatrix_strict a).trans (P.bandPrimitive_rank.trans gk))
  omega

/-- The large-window rank lemma at the stage argument's degree budget. -/
theorem compressedBand_large_rank
    {K : Type*} [Field K] {k g : ℕ} (hk : 0 < k)
    (P : CompressedBand K (4*k*k-1) g) : k ≤ g := by
  have hw : 0 < 4*k*k := Nat.mul_pos (Nat.mul_pos (by decide) hk) hk
  exact compressedBand_rank_of_width hk (by omega) P

end RKResearch.Certified.Graded.Chronological
