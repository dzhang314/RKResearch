module

public import RKCert.ReviewedNative.SDIRK8RegionalFactors
public import RKCert.ReviewedNative.SDIRK8CutCandidatesB

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem region1256 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 2 5 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .C)=0 := by
  exact group_of_gate g nz tall 37350646147300003455852202688512 (by decide) .C f1256 (by decide) ((factored1256 g).symm.trans z)

theorem region1345 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 3 4 5=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .D)=0 := by
  exact group_of_gate g nz tall 19123530827417601769396327776518144 (by decide) .D f1345 (by decide) ((factored1345 g).symm.trans z)

theorem region1346 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 3 4 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .D)=0 := by
  exact group_of_gate g nz tall 37350646147300003455852202688512 (by decide) .D f1346 (by decide) ((factored1346 g).symm.trans z)

theorem region1356 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 3 5 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .B)=0 := by
  exact group_of_gate g nz tall 37350646147300003455852202688512 (by decide) .B f1356 (by decide) ((factored1356 g).symm.trans z)

theorem region1456 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 1 4 5 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .A)=0 := by
  exact group_of_gate g nz tall 37350646147300003455852202688512 (by decide) .A f1456 (by decide) ((factored1456 g).symm.trans z)

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
