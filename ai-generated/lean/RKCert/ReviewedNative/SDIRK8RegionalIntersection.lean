module

public import RKCert.ReviewedNative.SDIRK8RegionalQuartetsA
public import RKCert.ReviewedNative.SDIRK8RegionalQuartetsB
public import RKCert.ReviewedNative.SDIRK8RegionalQuartetsC
public import RKCert.ReviewedNative.SDIRK8ResidualFactorAB
public import RKCert.ReviewedNative.SDIRK8ResidualFactorAC
public import RKCert.ReviewedNative.SDIRK8ResidualFactorAD
public import RKCert.ReviewedNative.SDIRK8ResidualFactorBC
public import RKCert.ReviewedNative.SDIRK8ResidualFactorBD
public import RKCert.ReviewedNative.SDIRK8ResidualFactorCD

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem region_at (g : K) (nz : g≠0) (tall : L g≠0) (q : Layout) (m : q∈layouts)
    (z : projection g q.a q.k q.l q.d=0) : eval d9 g=0 ∨ Packing.read g (groupExpr (layoutGroup q))=0 := by
  simp only [layouts,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact region1234 g nz tall z
  · exact region1235 g nz tall z
  · exact region1236 g nz tall z
  · exact region1245 g nz tall z
  · exact region1246 g nz tall z
  · exact region1256 g nz tall z
  · exact region1345 g nz tall z
  · exact region1346 g nz tall z
  · exact region1356 g nz tall z
  · exact region1456 g nz tall z
  · exact region2345 g nz tall z
  · exact region2346 g nz tall z
  · exact region2356 g nz tall z
  · exact region2456 g nz tall z
  · exact region3456 g nz tall z
theorem incompatible_groups (g : K) (c d : FactorGroup) (diff : c≠d) :
    ¬(Packing.read g (groupExpr c)=0 ∧ Packing.read g (groupExpr d)=0) := by
  cases c <;> cases d
  · exact fun _=>diff rfl
  · exact incompatibleAB g
  · exact incompatibleAC g
  · exact incompatibleAD g
  · exact fun z=>incompatibleAB g z.symm
  · exact fun _=>diff rfl
  · exact incompatibleBC g
  · exact incompatibleBD g
  · exact fun z=>incompatibleAC g z.symm
  · exact fun z=>incompatibleBC g z.symm
  · exact fun _=>diff rfl
  · exact incompatibleCD g
  · exact fun z=>incompatibleAD g z.symm
  · exact fun z=>incompatibleBD g z.symm
  · exact fun z=>incompatibleCD g z.symm
  · exact fun _=>diff rfl

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
