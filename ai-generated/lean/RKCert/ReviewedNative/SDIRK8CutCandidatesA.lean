module

public import RKCert.ReviewedNative.SDIRK8CutFactorGuard
public import RKCert.ReviewedNative.SDIRK8CutPacked1234
public import RKCert.ReviewedNative.SDIRK8CutPacked1235
public import RKCert.ReviewedNative.SDIRK8CutPacked1236
public import RKCert.ReviewedNative.SDIRK8CutPacked1245
public import RKCert.ReviewedNative.SDIRK8CutPacked1246

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem candidates1234 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 2 3 4=0) : candidate g := by
  rw [factored1234] at h
  exact candidates_of_gate g strict tall 735172768117305968021538905517981696 (by decide) f1234 (by decide) h

theorem candidates1235 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 2 3 5=0) : candidate g := by
  rw [factored1235] at h
  exact candidates_of_gate g strict tall 19123530827417601769396327776518144 (by decide) f1235 (by decide) h

theorem candidates1236 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 2 3 6=0) : candidate g := by
  rw [factored1236] at h
  exact candidates_of_gate g strict tall 37350646147300003455852202688512 (by decide) f1236 (by decide) h

theorem candidates1245 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 2 4 5=0) : candidate g := by
  rw [factored1245] at h
  exact candidates_of_gate g strict tall 19123530827417601769396327776518144 (by decide) f1245 (by decide) h

theorem candidates1246 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 1 2 4 6=0) : candidate g := by
  rw [factored1246] at h
  exact candidates_of_gate g strict tall 37350646147300003455852202688512 (by decide) f1246 (by decide) h

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
