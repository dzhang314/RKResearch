module

public import RKCert.ReviewedNative.SDIRK8MarkSecL4Rows0
public import RKCert.ReviewedNative.SDIRK8MarkSecL4Rows1
public import RKCert.ReviewedNative.SDIRK8MarkSecL4Rows2
public import RKCert.ReviewedNative.SDIRK8MarkSecL4Points0
public import RKCert.ReviewedNative.SDIRK8MarkSecL4Points1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
theorem goodL4 {K : Type*} [Field K] [CharZero K] (g : K)
    (nz : IntegerPolyRootReplay.eval rL4 g*IntegerPolyRootReplay.eval (lin 4 3) g≠0) :
    (projection .late g).eval 4≠0 := by
  suffices H : (projection .late g).eval ((4:ℤ):K)≠0 by simpa only [Int.cast_ofNat] using H
  apply good_section .late 4 g pL4 uL4 vL4 rL4 nz
  · apply fit_gate
    intro i
    fin_cases i
    · exact eq_of_packed g packedL4Pt0
    · exact eq_of_packed g packedL4Pt1
    · exact eq_of_packed g packedL4Pt2
    · exact eq_of_packed g packedL4Pt3
    · exact eq_of_packed g packedL4Pt4
    · exact eq_of_packed g packedL4Pt5
    · exact eq_of_packed g packedL4Pt6
    · exact eq_of_packed g packedL4Pt7
    · exact eq_of_packed g packedL4Pt8
    · exact eq_of_packed g packedL4Pt9
  · intro y
    exact collect_rows y (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) (IntegerPolyRootReplay.eval rL4 g)
      (actualL4Row0 g) (actualL4Row1 g) (actualL4Row2 g) (actualL4Row3 g) (actualL4Row4 g) (actualL4Row5 g) (actualL4Row6 g) (actualL4Row7 g) (actualL4Row8 g) (actualL4Row9 g) (actualL4RowA g) (actualL4RowB g)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
