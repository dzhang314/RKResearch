module

public import RKCert.ReviewedNative.SDIRK8MarkSecL3Rows0
public import RKCert.ReviewedNative.SDIRK8MarkSecL3Rows1
public import RKCert.ReviewedNative.SDIRK8MarkSecL3Rows2
public import RKCert.ReviewedNative.SDIRK8MarkSecL3Points0
public import RKCert.ReviewedNative.SDIRK8MarkSecL3Points1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
theorem goodL3 {K : Type*} [Field K] [CharZero K] (g : K)
    (nz : IntegerPolyRootReplay.eval rL3 g*IntegerPolyRootReplay.eval (lin 3 3) g≠0) :
    (projection .late g).eval 3≠0 := by
  suffices H : (projection .late g).eval ((3:ℤ):K)≠0 by simpa only [Int.cast_ofNat] using H
  apply good_section .late 3 g pL3 uL3 vL3 rL3 nz
  · apply fit_gate
    intro i
    fin_cases i
    · exact eq_of_packed g packedL3Pt0
    · exact eq_of_packed g packedL3Pt1
    · exact eq_of_packed g packedL3Pt2
    · exact eq_of_packed g packedL3Pt3
    · exact eq_of_packed g packedL3Pt4
    · exact eq_of_packed g packedL3Pt5
    · exact eq_of_packed g packedL3Pt6
    · exact eq_of_packed g packedL3Pt7
    · exact eq_of_packed g packedL3Pt8
    · exact eq_of_packed g packedL3Pt9
  · intro y
    exact collect_rows y (values g (lin 3)) (values g uL3) (values g pL3) (values g vL3) (IntegerPolyRootReplay.eval rL3 g)
      (actualL3Row0 g) (actualL3Row1 g) (actualL3Row2 g) (actualL3Row3 g) (actualL3Row4 g) (actualL3Row5 g) (actualL3Row6 g) (actualL3Row7 g) (actualL3Row8 g) (actualL3Row9 g) (actualL3RowA g) (actualL3RowB g)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
