module

public import RKCert.ReviewedNative.SDIRK8CutFactorGuard
public import RKCert.ReviewedNative.SDIRK8CutPacked1256
public import RKCert.ReviewedNative.SDIRK8CutPacked1345
public import RKCert.ReviewedNative.SDIRK8CutPacked1346
public import RKCert.ReviewedNative.SDIRK8CutPacked1356
public import RKCert.ReviewedNative.SDIRK8CutPacked1456

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem candidates1256 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 2 5 6=0) : candidate g := by
  rw [factored1256] at h
  exact candidates_of_gate g strict tall 37350646147300003455852202688512 (by decide) f1256 (by decide) h

theorem candidates1345 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 3 4 5=0) : candidate g := by
  rw [factored1345] at h
  exact candidates_of_gate g strict tall 19123530827417601769396327776518144 (by decide) f1345 (by decide) h

theorem candidates1346 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 3 4 6=0) : candidate g := by
  rw [factored1346] at h
  exact candidates_of_gate g strict tall 37350646147300003455852202688512 (by decide) f1346 (by decide) h

theorem candidates1356 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 3 5 6=0) : candidate g := by
  rw [factored1356] at h
  exact candidates_of_gate g strict tall 37350646147300003455852202688512 (by decide) f1356 (by decide) h

theorem candidates1456 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 4 5 6=0) : candidate g := by
  rw [factored1456] at h
  exact candidates_of_gate g strict tall 37350646147300003455852202688512 (by decide) f1456 (by decide) h

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
