module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveG1I3Degree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3SamplePilot
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! Both incidence polynomials have degree at most 252.
The fixed grid contains 253 distinct residues and avoids
0, 1 and 2. A complete range check would therefore identify
the polynomials. This module does not perform that check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker Polynomial

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

/-- Join adjacent tested ranges without re-evaluating their points. -/
theorem incidence_chunk_append {lo m n : ℕ} (a : incidenceChunk lo m=true)
    (b : incidenceChunk (lo+m) n=true) : incidenceChunk lo (m+n)=true := by
  simp only [incidenceChunk,List.all_eq_true] at a b ⊢
  intro k hk
  have klt := List.mem_range.mp hk
  by_cases h : k<m
  · exact a k (List.mem_range.mpr h)
  · let j := k-m
    have jlt : j<n := by omega
    have hx : lo+m+j=lo+k := by omega
    simpa only [hx] using b j (List.mem_range.mpr jlt)

def sampleGrid (i : Fin 253) : ZMod 1031 := sampleArg i.val

theorem sample_grid_injective : Function.Injective sampleGrid := by
  intro i j h
  have i0 := i.isLt
  have j0 := j.isLt
  have hi : i.val+3<1031 := by omega
  have hj : j.val+3<1031 := by omega
  have hv := congrArg ZMod.val h
  change ((i.val+3:ℕ):ZMod 1031).val=((j.val+3:ℕ):ZMod 1031).val at hv
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at hv
  exact Fin.ext (Nat.add_right_cancel hv)

theorem sample_grid_avoids_small (i : Fin 253) (c : ℕ) (hc : c≤2) :
    sampleGrid i≠(c:ZMod 1031) := by
  intro h
  have i0 := i.isLt
  have hi : i.val+3<1031 := by omega
  have hc' : c<1031 := by omega
  have hv := congrArg ZMod.val h
  change ((i.val+3:ℕ):ZMod 1031).val=(c:ZMod 1031).val at hv
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hc'] at hv
  omega

theorem sample_grid_unit (i : Fin 253) : IsUnit (sampleGrid i) := by
  apply isUnit_iff_ne_zero.mpr
  simpa only [Nat.cast_zero] using sample_grid_avoids_small i 0 (by decide)

theorem archive_receipt_I3_g1_natDegree_le : G1Receipt.receiptI3.natDegree≤252 := by
  change (IntegerPolyRootReplay.eval G1Receipt.i3Blocks.flatten (X:(ZMod 1031)[X])).natDegree≤252
  have len : (G1Receipt.i3Blocks.map List.length).sum-1≤252 := by decide
  exact (horner_degree G1Receipt.i3Blocks.flatten).trans (by simpa only [List.length_flatten] using len)

theorem archive_opposite_I3_eq_receipt_of_grid (h : incidenceChunk 0 253=true) :
    archiveOppositeI3 (1:ZMod 1031) 559=G1Receipt.receiptI3 := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ sample_grid_injective
  · intro i
    simpa only [sampleGrid,zero_add] using incidence_eval_eq_of_chunk h i.val i.isLt
  · rw [Fintype.card_fin]
    exact max_lt_iff.mpr
      ⟨Nat.lt_succ_of_le archive_opposite_I3_g1_natDegree_le,
        Nat.lt_succ_of_le archive_receipt_I3_g1_natDegree_le⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples
