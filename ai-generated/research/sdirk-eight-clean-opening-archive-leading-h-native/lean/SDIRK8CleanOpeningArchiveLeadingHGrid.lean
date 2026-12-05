module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingQMatch
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingLHData
public import RKCert.ReviewedNative.IntegerChunkedBezout
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! The actual raw V^348 coefficient has diagonal degree at most
577 at U=559 in F1031. The receipt has degree at most 522.
A conditional grid collector needs 578 distinct diagonal values;
no arithmetic sample is paid here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open LeadingQSection

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

noncomputable def receiptHPoly : (ZMod 1031)[X] :=
  IntegerPolyRootReplay.eval hBlocks.flatten X

def receiptHAt (g : ZMod 1031) : ZMod 1031 :=
  Chunked.readBlocks g hBlocks

def hSample (i : ℕ) : Bool :=
  decide (suppliedLeadingI3At (qSampleArg i)=receiptHAt (qSampleArg i))

def hChunk (start count : ℕ) : Bool :=
  (List.range count).all (fun k=>hSample (start+k))

theorem receipt_h_eval (g : ZMod 1031) : receiptHPoly.eval g=receiptHAt g := by
  calc
    _=IntegerPolyRootReplay.eval hBlocks.flatten g := by
      simpa only [receiptHPoly,coe_evalRingHom,eval_X] using
        (map_horner (evalRingHom g) (X:(ZMod 1031)[X]) hBlocks.flatten)
    _=_ := Chunked.values g hBlocks

theorem h_chunk_append {lo m n : ℕ} (a : hChunk lo m=true)
    (b : hChunk (lo+m) n=true) : hChunk lo (m+n)=true := by
  simp only [hChunk,List.all_eq_true] at a b ⊢
  intro k hk
  have klt:=List.mem_range.mp hk
  by_cases h : k<m
  · exact a k (List.mem_range.mpr h)
  · let j:=k-m
    have jlt : j<n := by omega
    have hx : lo+m+j=lo+k := by omega
    simpa only [hx] using b j (List.mem_range.mpr jlt)

theorem h_eval_eq_of_chunk {start count : ℕ} (h : hChunk start count=true)
    (j : ℕ) (hj : j<count) :
    (leadingArchiveRawI3 (X:(ZMod 1031)[X]) (C (559:ZMod 1031))).eval (qSampleArg (start+j))=
      receiptHPoly.eval (qSampleArg (start+j)) := by
  rw [leading_I3_eval_1031,receipt_h_eval]
  have row : hSample (start+j)=true :=
    (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  exact of_decide_eq_true row

def hGrid (i : Fin 578) : ZMod 1031 := qSampleArg i.val

theorem h_grid_injective : Function.Injective hGrid := by
  intro i j h
  have hi : i.val<1031 := i.isLt.trans (by decide)
  have hj : j.val<1031 := j.isLt.trans (by decide)
  have hv:=congrArg ZMod.val h
  change ((i.val:ℕ):ZMod 1031).val=((j.val:ℕ):ZMod 1031).val at hv
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at hv
  exact Fin.ext hv

theorem receipt_h_degree : receiptHPoly.natDegree≤522 := by
  change (IntegerPolyRootReplay.eval hBlocks.flatten (X:(ZMod 1031)[X])).natDegree≤522
  have len : (hBlocks.map List.length).sum-1≤522 := by decide
  exact (horner_degree hBlocks.flatten).trans (by simpa only [List.length_flatten] using len)

theorem leading_h_eq_receipt_of_grid (h : hChunk 0 578=true) :
    leadingArchiveRawI3 (X:(ZMod 1031)[X]) (C (559:ZMod 1031))=receiptHPoly := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ h_grid_injective
  · intro i
    simpa only [hGrid,zero_add] using h_eval_eq_of_chunk h i.val i.isLt
  · rw [Fintype.card_fin]
    exact max_lt_iff.mpr
      ⟨Nat.lt_succ_of_le leading_I3_diagonal_degree_1031,
        Nat.lt_succ_of_le (receipt_h_degree.trans (by decide))⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
