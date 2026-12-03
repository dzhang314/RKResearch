module

public import RKCert.ReviewedNative.SDIRK8MarkSecC3Rows0
public import RKCert.ReviewedNative.SDIRK8MarkSecC3Rows1
public import RKCert.ReviewedNative.SDIRK8MarkSecC3Rows2
public import RKCert.ReviewedNative.SDIRK8MarkSecC3Points0
public import RKCert.ReviewedNative.SDIRK8MarkSecC3Points1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
theorem goodC3 {K : Type*} [Field K] [CharZero K] (g : K)
    (nz : IntegerPolyRootReplay.eval rC3 g*IntegerPolyRootReplay.eval (lin 3 3) g≠0) :
    (projection .central g).eval 3≠0 := by
  suffices H : (projection .central g).eval ((3:ℤ):K)≠0 by simpa only [Int.cast_ofNat] using H
  apply good_section .central 3 g pC3 uC3 vC3 rC3 nz
  · apply fit_gate
    intro i
    fin_cases i
    · exact eq_of_packed g packedC3Pt0
    · exact eq_of_packed g packedC3Pt1
    · exact eq_of_packed g packedC3Pt2
    · exact eq_of_packed g packedC3Pt3
    · exact eq_of_packed g packedC3Pt4
    · exact eq_of_packed g packedC3Pt5
    · exact eq_of_packed g packedC3Pt6
    · exact eq_of_packed g packedC3Pt7
    · exact eq_of_packed g packedC3Pt8
    · exact eq_of_packed g packedC3Pt9
  · intro y
    exact collect_rows y (values g (lin 3)) (values g uC3) (values g pC3) (values g vC3) (IntegerPolyRootReplay.eval rC3 g)
      (actualC3Row0 g) (actualC3Row1 g) (actualC3Row2 g) (actualC3Row3 g) (actualC3Row4 g) (actualC3Row5 g) (actualC3Row6 g) (actualC3Row7 g) (actualC3Row8 g) (actualC3Row9 g) (actualC3RowA g) (actualC3RowB g)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
