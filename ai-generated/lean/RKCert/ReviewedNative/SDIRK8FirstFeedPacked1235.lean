module

public import RKCert.ReviewedNative.SDIRK8FirstFeedPolynomial
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialA

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing PackedCuts

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem first_packed1235 : equalCheck radix (crossExpr s1235 jPoly)
    (quotientGate (-577484122750976) residualA)=true := by decide

theorem first_factor1235 {K : Type*} [Field K] [CharZero K] (g : K) (nz : g≠0)
    (tl : ShiftedWords.L g≠0)
    (h : (bezout (firstCubic g 1 3 5) (onCubic (fun p=>eval p g) jPoly)).det=0) :
    eval residualA g=0 := by
  apply quotient_zero g nz tl (-577484122750976) (by decide)
  have raw:=cross_spec g 1 2 3 5 jPoly
  rw [material1235] at raw
  exact (eq_of_packed g first_packed1235).symm.trans (raw.trans h)

end RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
