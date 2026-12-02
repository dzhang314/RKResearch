module

public import RKCert.ReviewedNative.SDIRK8CutFactorGuard
public import RKCert.ReviewedNative.SDIRK8CutPacked2345
public import RKCert.ReviewedNative.SDIRK8CutPacked2346
public import RKCert.ReviewedNative.SDIRK8CutPacked2356
public import RKCert.ReviewedNative.SDIRK8CutPacked2456
public import RKCert.ReviewedNative.SDIRK8CutPacked3456

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem candidates2345 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 2 3 4 5=0) : candidate g := by
  rw [factored2345] at h
  exact candidates_of_gate g strict tall 9791247783637812105930919821577289728 (by decide) f2345 (by decide) h

theorem candidates2346 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 2 3 4 6=0) : candidate g := by
  rw [factored2346] at h
  exact candidates_of_gate g strict tall 19123530827417601769396327776518144 (by decide) f2346 (by decide) h

theorem candidates2356 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 2 3 5 6=0) : candidate g := by
  rw [factored2356] at h
  exact candidates_of_gate g strict tall 19123530827417601769396327776518144 (by decide) f2356 (by decide) h

theorem candidates2456 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 2 4 5 6=0) : candidate g := by
  rw [factored2456] at h
  exact candidates_of_gate g strict tall 19123530827417601769396327776518144 (by decide) f2456 (by decide) h

theorem candidates3456 (g : K) (strict : g≠0) (tall : L g≠0)
    (h : projection g 3 4 5 6=0) : candidate g := by
  rw [factored3456] at h
  exact candidates_of_gate g strict tall 735172768117305968021538905517981696 (by decide) f3456 (by decide) h

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
