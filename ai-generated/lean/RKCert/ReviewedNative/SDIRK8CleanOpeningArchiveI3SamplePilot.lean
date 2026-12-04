module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveG1Cofactors
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionBezout

@[expose] public section

/-! The scalar computations reuse the original incidence and its
actual primitive cofactors. One capsule covers eight points;
it neither proves a degree bound nor interpolates the section. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker Polynomial
open G1RawFit

def sampleArg (k : ℕ) : ZMod 1031 := ((k+3:ℕ):ZMod 1031)

def archiveI3At (x : ZMod 1031) : ZMod 1031 :=
  archivePrimitiveI3 1 559 x (fun i=>IntegerPolyRootReplay.eval (archiveG1QCoeffs i) x)

def receiptI3At (x : ZMod 1031) : ZMod 1031 :=
  Chunked.readBlocks x G1Receipt.i3Blocks

def incidenceSample (k : ℕ) : Bool :=
  decide (archiveI3At (sampleArg k)=receiptI3At (sampleArg k))

def incidenceChunk (start count : ℕ) : Bool :=
  (List.range count).all (fun k=>incidenceSample (start+k))

theorem archive_i3_scalar_exact (x : ZMod 1031) :
    (archiveOppositeI3 (1:ZMod 1031) 559).eval x = archiveI3At x := by
  have cofs : archiveSectionCofactors (C (1:ZMod 1031)) (C (559:ZMod 1031)) X=archiveG1Q :=
    funext archive_g1_primitive_q
  have map := archivePrimitiveI3_map (evalRingHom x)
    (C (1:ZMod 1031)) (C (559:ZMod 1031)) X archiveG1Q
  simp only [coe_evalRingHom,eval_C,eval_X] at map
  have q : (fun i=>(archiveG1Q i).eval x)=
      fun i=>IntegerPolyRootReplay.eval (archiveG1QCoeffs i) x := by
    funext i
    simpa only [archiveG1Q,coe_evalRingHom,eval_X] using
      (map_horner (evalRingHom x) (X:(ZMod 1031)[X]) (archiveG1QCoeffs i))
  calc
    _ = (archivePrimitiveI3 (C (1:ZMod 1031)) (C (559:ZMod 1031)) X archiveG1Q).eval x := by
      rw [archiveOppositeI3,cofs]
    _ = archivePrimitiveI3 1 559 x (fun i=>(archiveG1Q i).eval x) := map
    _ = _ := congrArg (archivePrimitiveI3 (1:ZMod 1031) 559 x) q

theorem receipt_i3_scalar_exact (x : ZMod 1031) :
    G1Receipt.receiptI3.eval x=receiptI3At x := by
  calc
    _ = IntegerPolyRootReplay.eval G1Receipt.i3Blocks.flatten x := by
      simpa only [G1Receipt.receiptI3,coe_evalRingHom,eval_X] using
        (map_horner (evalRingHom x) (X:(ZMod 1031)[X]) G1Receipt.i3Blocks.flatten)
    _ = _ := Chunked.values x G1Receipt.i3Blocks

theorem incidence_eval_eq_of_chunk {start count : ℕ} (h : incidenceChunk start count=true)
    (j : ℕ) (hj : j<count) :
    (archiveOppositeI3 (1:ZMod 1031) 559).eval (sampleArg (start+j))=
      G1Receipt.receiptI3.eval (sampleArg (start+j)) := by
  rw [archive_i3_scalar_exact,receipt_i3_scalar_exact]
  have test : incidenceSample (start+j)=true :=
    (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  exact of_decide_eq_true test

set_option maxRecDepth 2048 in
theorem incidence_first_eight : incidenceChunk 0 8=true := by decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples
