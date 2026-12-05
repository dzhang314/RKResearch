module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingQMap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingQData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingDiagonalI3Degree
public import RKCert.ReviewedNative.IntegerKroneckerTransfer
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Forty-three distinct diagonal evaluations identify each
actual leading cofactor (cap42) with its independent receipt
(cap29). This is a conditional grid collector, not yet payment
of any numerical sample. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingQSection
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

def qSampleArg (k : ℕ) : ZMod 1031 := (k:ZMod 1031)

def receiptQAt (g : ZMod 1031) (i : Fin 4) : ZMod 1031 :=
  IntegerPolyRootReplay.eval (qCoeffs i) g

noncomputable def receiptQPoly (i : Fin 4) : (ZMod 1031)[X] :=
  IntegerPolyRootReplay.eval (qCoeffs i) X

def qSample (k : ℕ) : Bool :=
  (List.finRange 4).all (fun i=>decide
    (leadingArchivedRawClockCofactors (qSampleArg k) 559 i=receiptQAt (qSampleArg k) i))

def qChunk (start count : ℕ) : Bool :=
  (List.range count).all (fun k=>qSample (start+k))

theorem receipt_q_eval (g : ZMod 1031) (i : Fin 4) :
    (receiptQPoly i).eval g=receiptQAt g i := by
  simpa only [receiptQPoly,receiptQAt,coe_evalRingHom,eval_X] using
    (map_horner (evalRingHom g) (X:(ZMod 1031)[X]) (qCoeffs i))

theorem q_chunk_append {lo m n : ℕ} (a : qChunk lo m=true)
    (b : qChunk (lo+m) n=true) : qChunk lo (m+n)=true := by
  simp only [qChunk,List.all_eq_true] at a b ⊢
  intro k hk
  have klt:=List.mem_range.mp hk
  by_cases h : k<m
  · exact a k (List.mem_range.mpr h)
  · let j:=k-m
    have jlt : j<n := by omega
    have hx : lo+m+j=lo+k := by omega
    simpa only [hx] using b j (List.mem_range.mpr jlt)

theorem q_eval_eq_of_chunk {start count : ℕ} (h : qChunk start count=true)
    (j : ℕ) (hj : j<count) (i : Fin 4) :
    (leadingArchivedRawClockCofactors (X:(ZMod 1031)[X]) (C (559:ZMod 1031)) i).eval
      (qSampleArg (start+j))=(receiptQPoly i).eval (qSampleArg (start+j)) := by
  rw [leading_archive_raw_Q_eval,receipt_q_eval]
  have row : qSample (start+j)=true :=
    (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  exact of_decide_eq_true ((List.all_eq_true.mp row) i (List.mem_finRange i))

def qGrid (i : Fin 43) : ZMod 1031 := qSampleArg i.val

theorem q_grid_injective : Function.Injective qGrid := by
  intro i j h
  have hi : i.val<1031 := i.isLt.trans (by decide)
  have hj : j.val<1031 := j.isLt.trans (by decide)
  have hv:=congrArg ZMod.val h
  change ((i.val:ℕ):ZMod 1031).val=((j.val:ℕ):ZMod 1031).val at hv
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at hv
  exact Fin.ext hv

theorem receipt_q_degree (i : Fin 4) : (receiptQPoly i).natDegree≤29 := by
  change (IntegerPolyRootReplay.eval (qCoeffs i) (X:(ZMod 1031)[X])).natDegree≤29
  apply (horner_degree (qCoeffs i)).trans
  fin_cases i <;> decide

theorem leading_q_eq_receipt_of_grid (h : qChunk 0 43=true) (i : Fin 4) :
    leadingArchivedRawClockCofactors (X:(ZMod 1031)[X]) (C (559:ZMod 1031)) i=
      receiptQPoly i := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ q_grid_injective
  · intro j
    simpa only [qGrid,zero_add] using q_eval_eq_of_chunk h j.val j.isLt i
  · rw [Fintype.card_fin]
    exact max_lt_iff.mpr
      ⟨Nat.lt_succ_of_le (leading_raw_cofactors_diagonal_degree (559:ZMod 1031) i),
        Nat.lt_succ_of_le ((receipt_q_degree i).trans (by decide))⟩

theorem leading_q_degree_of_grid (h : qChunk 0 43=true) (i : Fin 4) :
    (leadingArchivedRawClockCofactors (X:(ZMod 1031)[X]) (C (559:ZMod 1031)) i).natDegree≤29 := by
  rw [leading_q_eq_receipt_of_grid h i]
  exact receipt_q_degree i

theorem leading_I3_degree_of_q_grid (h : qChunk 0 43=true) :
    (leadingArchiveRawI3 (X:(ZMod 1031)[X]) (C (559:ZMod 1031))).natDegree≤577 :=
  leading_I3_diagonal_degree_of_q (559:ZMod 1031) _ 29 (leading_q_degree_of_grid h)

def suppliedLeadingI3At (g : ZMod 1031) : ZMod 1031 :=
  leadingArchiveI3FromQ g 559 (receiptQAt g)

theorem leading_I3_eval_of_q_grid (h : qChunk 0 43=true) (g : ZMod 1031) :
    (leadingArchiveRawI3 (X:(ZMod 1031)[X]) (C (559:ZMod 1031))).eval g=
      suppliedLeadingI3At g := by
  rw [leading_archive_raw_I3_eval]
  change leadingArchiveI3FromQ g 559 (leadingArchivedRawClockCofactors g 559)=
    leadingArchiveI3FromQ g 559 (receiptQAt g)
  have eq : leadingArchivedRawClockCofactors g 559=receiptQAt g := by
    funext i
    rw [←leading_archive_raw_Q_eval g (559:ZMod 1031) i,
      leading_q_eq_receipt_of_grid h i,receipt_q_eval]
  exact congrArg (leadingArchiveI3FromQ g 559) eq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingQSection
