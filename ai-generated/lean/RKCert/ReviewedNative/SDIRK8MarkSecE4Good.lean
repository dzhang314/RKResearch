module

public import RKCert.ReviewedNative.SDIRK8MarkSecE4Rows0
public import RKCert.ReviewedNative.SDIRK8MarkSecE4Rows1
public import RKCert.ReviewedNative.SDIRK8MarkSecE4Rows2
public import RKCert.ReviewedNative.SDIRK8MarkSecE4Points0
public import RKCert.ReviewedNative.SDIRK8MarkSecE4Points1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
theorem goodE4 {K : Type*} [Field K] [CharZero K] (g : K)
    (nz : IntegerPolyRootReplay.eval rE4 g*IntegerPolyRootReplay.eval (lin 4 3) g≠0) :
    (projection .early g).eval 4≠0 := by
  suffices H : (projection .early g).eval ((4:ℤ):K)≠0 by simpa only [Int.cast_ofNat] using H
  apply good_section .early 4 g pE4 uE4 vE4 rE4 nz
  · apply fit_gate
    intro i
    fin_cases i
    · exact eq_of_packed g packedE4Pt0
    · exact eq_of_packed g packedE4Pt1
    · exact eq_of_packed g packedE4Pt2
    · exact eq_of_packed g packedE4Pt3
    · exact eq_of_packed g packedE4Pt4
    · exact eq_of_packed g packedE4Pt5
    · exact eq_of_packed g packedE4Pt6
    · exact eq_of_packed g packedE4Pt7
    · exact eq_of_packed g packedE4Pt8
    · exact eq_of_packed g packedE4Pt9
  · intro y
    exact collect_rows y (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) (IntegerPolyRootReplay.eval rE4 g)
      (actualE4Row0 g) (actualE4Row1 g) (actualE4Row2 g) (actualE4Row3 g) (actualE4Row4 g) (actualE4Row5 g) (actualE4Row6 g) (actualE4Row7 g) (actualE4Row8 g) (actualE4Row9 g) (actualE4RowA g) (actualE4RowB g)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
