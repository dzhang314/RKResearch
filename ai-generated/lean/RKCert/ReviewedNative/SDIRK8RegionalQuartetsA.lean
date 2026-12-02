module

public import RKCert.ReviewedNative.SDIRK8RegionalFactors
public import RKCert.ReviewedNative.SDIRK8CutCandidatesA

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem region1234 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 2 3 4=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .A)=0 := by
  exact group_of_gate g nz tall 735172768117305968021538905517981696 (by decide) .A f1234 (by decide) ((factored1234 g).symm.trans z)

theorem region1235 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 2 3 5=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .A)=0 := by
  exact group_of_gate g nz tall 19123530827417601769396327776518144 (by decide) .A f1235 (by decide) ((factored1235 g).symm.trans z)

theorem region1236 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 2 3 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .A)=0 := by
  exact group_of_gate g nz tall 37350646147300003455852202688512 (by decide) .A f1236 (by decide) ((factored1236 g).symm.trans z)

theorem region1245 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 2 4 5=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .B)=0 := by
  exact group_of_gate g nz tall 19123530827417601769396327776518144 (by decide) .B f1245 (by decide) ((factored1245 g).symm.trans z)

theorem region1246 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 2 4 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .B)=0 := by
  exact group_of_gate g nz tall 37350646147300003455852202688512 (by decide) .B f1246 (by decide) ((factored1246 g).symm.trans z)

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
