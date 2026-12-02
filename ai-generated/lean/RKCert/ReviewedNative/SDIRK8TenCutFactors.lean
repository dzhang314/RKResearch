module

public import RKCert.ReviewedNative.SDIRK8CutCandidatesA
public import RKCert.ReviewedNative.SDIRK8CutCandidatesB
public import RKCert.ReviewedNative.SDIRK8CutCandidatesC
public import RKCert.ReviewedNative.SDIRK8TrueCutProjection
public import RKCert.ReviewedNative.IntegerHornerOrderedGuard

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ShiftedWords GradedPathHeight

/-! A strict diagonal at depth at most seven must vanish at one of the ten
original explicitly exposed integer polynomials. The ordered-field corollary
in particular excludes every negative true diagonal. -/

variable {K : Type*} [Field K] [CharZero K]

theorem retained_of_shallow {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I K} {b : I→K}
    (ho : HasOrder 8 A b) (width : Fintype.card I≤10) (g : K) (strict : g≠0)
    (short : ∀ j,¬ Steps (edgeMatrix A g) b 8 j) : candidate g := by
  obtain ⟨tall,q,m,h⟩ := true_finite_projection ho width g short
  simp only [layouts,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact candidates1234 g strict tall h
  · exact candidates1235 g strict tall h
  · exact candidates1236 g strict tall h
  · exact candidates1245 g strict tall h
  · exact candidates1246 g strict tall h
  · exact candidates1256 g strict tall h
  · exact candidates1345 g strict tall h
  · exact candidates1346 g strict tall h
  · exact candidates1356 g strict tall h
  · exact candidates1456 g strict tall h
  · exact candidates2345 g strict tall h
  · exact candidates2346 g strict tall h
  · exact candidates2356 g strict tall h
  · exact candidates2456 g strict tall h
  · exact candidates3456 g strict tall h

theorem all_retained_alternate : retained.all strictAlternation=true := by decide

theorem candidate_positive {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : F) (h : candidate x) : 0<x := by
  by_contra! nonpos
  obtain ⟨p,mem,z⟩ := h
  exact strictAlternation_sound x nonpos p (List.all_eq_true.mp all_retained_alternate p mem) z

theorem genuine_eight_steps_of_negative {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Fintype I] [DecidableEq I] {A : Matrix I I F} {b : I→F} (ho : HasOrder 8 A b)
    (width : Fintype.card I≤10) (g : F) (neg : g<0) : ∃ j, Steps (edgeMatrix A g) b 8 j := by
  by_contra! nothere
  exact (not_lt_of_ge neg.le) (candidate_positive g (retained_of_shallow ho width g neg.ne nothere))

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
