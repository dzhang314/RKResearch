module

public import RKCert.ReviewedNative.GradedSupportWordScan

@[expose] public section

/-! A zero at the only physical site of a boundary moves that boundary
one slot. Arbitrary diagonal marks, without centering, retain support. -/
namespace RKResearch.Certified.GradedPathHeight.Profile
variable {I R : Type*} [Zero R] {N : Matrix I I R} {b v : I→R} {k H : ℕ} {i : I}

theorem col_without_site (D : Profile N b H) (site : D.Alone k i) (h : D.Col k v) (lost : v i=0) :
    D.Col (k+1) v := by
  intro j aj nz
  have low:=h j aj nz
  by_contra! fail
  exact nz ((congrArg v (site.2.2 j aj (by omega))).trans lost)

theorem row_without_site (D : Profile N b H) (site : D.Alone (k+1) i) (h : D.Row (k+1) v) (lost : v i=0) :
    D.Row k v := by
  intro j nz
  obtain ⟨live,up⟩:=h j nz
  refine ⟨live,?_⟩
  by_contra! fail
  exact nz ((congrArg v (site.2.2 j live (by omega))).trans lost)

end RKResearch.Certified.GradedPathHeight.Profile

namespace RKResearch.Certified.Graded.ShiftedProbes
open GradedPathHeight ShiftedWords
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {A : Matrix I I K} {b x : I→K} {g : K} {H k : ℕ}

theorem ordinary_mark_keeps (D : Profile (edgeMatrix A g) b H) (h : D.Col k x) (c : K) :
    D.Col k (act A (.mark c) x) := by
  rw [act_mark]
  intro i ai nz
  exact h i ai (right_ne_zero_of_mul nz)

end RKResearch.Certified.Graded.ShiftedProbes
