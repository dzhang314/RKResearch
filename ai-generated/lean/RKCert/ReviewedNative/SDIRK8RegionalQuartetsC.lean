module

public import RKCert.ReviewedNative.SDIRK8RegionalFactors
public import RKCert.ReviewedNative.SDIRK8CutCandidatesC

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem region2345 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 2 3 4 5=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .D)=0 := by
  exact group_of_gate g nz tall 9791247783637812105930919821577289728 (by decide) .D f2345 (by decide) ((factored2345 g).symm.trans z)

theorem region2346 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 2 3 4 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .D)=0 := by
  exact group_of_gate g nz tall 19123530827417601769396327776518144 (by decide) .D f2346 (by decide) ((factored2346 g).symm.trans z)

theorem region2356 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 2 3 5 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .B)=0 := by
  exact group_of_gate g nz tall 19123530827417601769396327776518144 (by decide) .B f2356 (by decide) ((factored2356 g).symm.trans z)

theorem region2456 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 2 4 5 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .A)=0 := by
  exact group_of_gate g nz tall 19123530827417601769396327776518144 (by decide) .A f2456 (by decide) ((factored2456 g).symm.trans z)

theorem region3456 (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g 3 4 5 6=0) :
    eval d9 g=0 ∨ Packing.read g (groupExpr .A)=0 := by
  exact group_of_gate g nz tall 735172768117305968021538905517981696 (by decide) .A f3456 (by decide) ((factored3456 g).symm.trans z)

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
