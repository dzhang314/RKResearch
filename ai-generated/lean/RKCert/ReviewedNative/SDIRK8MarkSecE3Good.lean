module

public import RKCert.ReviewedNative.SDIRK8MarkSecE3Rows0
public import RKCert.ReviewedNative.SDIRK8MarkSecE3Rows1
public import RKCert.ReviewedNative.SDIRK8MarkSecE3Rows2
public import RKCert.ReviewedNative.SDIRK8MarkSecE3Points0
public import RKCert.ReviewedNative.SDIRK8MarkSecE3Points1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
theorem goodE3 {K : Type*} [Field K] [CharZero K] (g : K)
    (nz : IntegerPolyRootReplay.eval rE3 g*IntegerPolyRootReplay.eval (lin 3 3) g≠0) :
    (projection .early g).eval 3≠0 := by
  suffices H : (projection .early g).eval ((3:ℤ):K)≠0 by simpa only [Int.cast_ofNat] using H
  apply good_section .early 3 g pE3 uE3 vE3 rE3 nz
  · apply fit_gate
    intro i
    fin_cases i
    · exact eq_of_packed g packedE3Pt0
    · exact eq_of_packed g packedE3Pt1
    · exact eq_of_packed g packedE3Pt2
    · exact eq_of_packed g packedE3Pt3
    · exact eq_of_packed g packedE3Pt4
    · exact eq_of_packed g packedE3Pt5
    · exact eq_of_packed g packedE3Pt6
    · exact eq_of_packed g packedE3Pt7
    · exact eq_of_packed g packedE3Pt8
    · exact eq_of_packed g packedE3Pt9
  · intro y
    exact collect_rows y (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) (IntegerPolyRootReplay.eval rE3 g)
      (actualE3Row0 g) (actualE3Row1 g) (actualE3Row2 g) (actualE3Row3 g) (actualE3Row4 g) (actualE3Row5 g) (actualE3Row6 g) (actualE3Row7 g) (actualE3Row8 g) (actualE3Row9 g) (actualE3RowA g) (actualE3RowB g)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
