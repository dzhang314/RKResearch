module

public import RKCert.ReviewedNative.SDIRK8MarkSecC4Rows0
public import RKCert.ReviewedNative.SDIRK8MarkSecC4Rows1
public import RKCert.ReviewedNative.SDIRK8MarkSecC4Rows2
public import RKCert.ReviewedNative.SDIRK8MarkSecC4Points0
public import RKCert.ReviewedNative.SDIRK8MarkSecC4Points1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
theorem goodC4 {K : Type*} [Field K] [CharZero K] (g : K)
    (nz : IntegerPolyRootReplay.eval rC4 g*IntegerPolyRootReplay.eval (lin 4 3) g≠0) :
    (projection .central g).eval 4≠0 := by
  suffices H : (projection .central g).eval ((4:ℤ):K)≠0 by simpa only [Int.cast_ofNat] using H
  apply good_section .central 4 g pC4 uC4 vC4 rC4 nz
  · apply fit_gate
    intro i
    fin_cases i
    · exact eq_of_packed g packedC4Pt0
    · exact eq_of_packed g packedC4Pt1
    · exact eq_of_packed g packedC4Pt2
    · exact eq_of_packed g packedC4Pt3
    · exact eq_of_packed g packedC4Pt4
    · exact eq_of_packed g packedC4Pt5
    · exact eq_of_packed g packedC4Pt6
    · exact eq_of_packed g packedC4Pt7
    · exact eq_of_packed g packedC4Pt8
    · exact eq_of_packed g packedC4Pt9
  · intro y
    exact collect_rows y (values g (lin 4)) (values g uC4) (values g pC4) (values g vC4) (IntegerPolyRootReplay.eval rC4 g)
      (actualC4Row0 g) (actualC4Row1 g) (actualC4Row2 g) (actualC4Row3 g) (actualC4Row4 g) (actualC4Row5 g) (actualC4Row6 g) (actualC4Row7 g) (actualC4Row8 g) (actualC4Row9 g) (actualC4RowA g) (actualC4RowB g)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
