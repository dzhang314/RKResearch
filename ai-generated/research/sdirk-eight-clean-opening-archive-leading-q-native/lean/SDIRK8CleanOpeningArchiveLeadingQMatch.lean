module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingQPilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingQChunk004
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingQChunk020

@[expose] public section

/-! Merge exactly 43 distinct diagonal evaluations. The
interpolation theorem reads the actual four raw opposite-leading
cofactors at U=559, in F1031. This tightens the raw incidence
degree cap to 577; it does not yet match its coefficient list. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingQSection
open Polynomial

theorem q_full_grid : qChunk 0 43=true := by
  have h008 : qChunk 0 8=true :=
    q_chunk_append (lo:=0) (m:=4) (n:=4) q_chunk_000 q_chunk_004
  have h012 : qChunk 0 12=true :=
    q_chunk_append (lo:=0) (m:=8) (n:=4) h008 q_chunk_008
  have h016 : qChunk 0 16=true :=
    q_chunk_append (lo:=0) (m:=12) (n:=4) h012 q_chunk_012
  have h020 : qChunk 0 20=true :=
    q_chunk_append (lo:=0) (m:=16) (n:=4) h016 q_chunk_016
  have h024 : qChunk 0 24=true :=
    q_chunk_append (lo:=0) (m:=20) (n:=4) h020 q_chunk_020
  have h028 : qChunk 0 28=true :=
    q_chunk_append (lo:=0) (m:=24) (n:=4) h024 q_chunk_024
  have h032 : qChunk 0 32=true :=
    q_chunk_append (lo:=0) (m:=28) (n:=4) h028 q_chunk_028
  have h036 : qChunk 0 36=true :=
    q_chunk_append (lo:=0) (m:=32) (n:=4) h032 q_chunk_032
  have h040 : qChunk 0 40=true :=
    q_chunk_append (lo:=0) (m:=36) (n:=4) h036 q_chunk_036
  exact q_chunk_append (lo:=0) (m:=40) (n:=3) h040 q_chunk_040

theorem leading_q_eq_receipt_1031 (i : Fin 4) :
    leadingArchivedRawClockCofactors (X:(ZMod 1031)[X]) (C (559:ZMod 1031)) i=
      receiptQPoly i :=
  leading_q_eq_receipt_of_grid q_full_grid i

theorem leading_q_eval_receipt_1031 (g : ZMod 1031) (i : Fin 4) :
    leadingArchivedRawClockCofactors g 559 i=receiptQAt g i := by
  rw [←leading_archive_raw_Q_eval g (559:ZMod 1031) i,leading_q_eq_receipt_1031 i,receipt_q_eval]

theorem leading_I3_diagonal_degree_1031 :
    (leadingArchiveRawI3 (X:(ZMod 1031)[X]) (C (559:ZMod 1031))).natDegree≤577 :=
  leading_I3_degree_of_q_grid q_full_grid

theorem leading_I3_eval_1031 (g : ZMod 1031) :
    (leadingArchiveRawI3 (X:(ZMod 1031)[X]) (C (559:ZMod 1031))).eval g=
      suppliedLeadingI3At g :=
  leading_I3_eval_of_q_grid q_full_grid g

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingQSection
