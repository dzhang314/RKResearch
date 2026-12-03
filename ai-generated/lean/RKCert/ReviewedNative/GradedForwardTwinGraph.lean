module

public import RKCert.ReviewedNative.GradedSignedRearWindow
public import RKCert.ReviewedNative.GradedPathHeightSparseDonors
public import RKCert.ReviewedNative.GradedPathHeightPairAt

@[expose] public section
/-! True incoming levels give complete rows. Neither inactive stages nor
unpaid equalities between sums of paths enter the window. -/
namespace RKResearch.Certified.GradedPathHeight.Profile
open RKResearch.Certified.Graded RKResearch.Certified.Graded.RearRead
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {N : Matrix I I K} {b : I→K} {H : ℕ} (D : Profile N b H)

omit [DecidableEq I] in
theorem sum_head_only {x : I} (ax : D.active x) (w : I→K) (S : Finset I)
    (contains : ∀ i,D.active i → D.level i<D.level x → w i≠0 → i∈S) :
    (N *ᵥ w) x=∑ j∈S,N x j*w j := by
  change (∑ i,N x i*w i)=_
  apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
  intro i _ outside
  by_contra live
  obtain ⟨ai,lt⟩:=D.raises x i ax (fun z=>live (by rw [z,zero_mul]))
  exact outside (contains i ai lt (fun z=>live (by rw [z,mul_zero])))

/-- The entire strict rows contain only these literal donors, even if
the source-to-carrier skipping edge is nonzero. -/
theorem front_window {z u v k : I} (src : D.Alone 0 z) (pair : D.PairAt 1 u v)
    (ak : D.active k) (lk : D.level k=2) :
    TwinWindow (mat N) z u v k (N u z) (N v z) (N k z) (N k u) (N k v) := by
  have zu : z≠u:=fun e=>by have h:=(congrArg D.level e);rw [src.2.1,pair.left.2] at h;contradiction
  have zv : z≠v:=fun e=>by have h:=(congrArg D.level e);rw [src.2.1,pair.right.2] at h;contradiction
  refine ⟨?_,fun w=>D.next_site_read src pair.left.1 pair.left.2 (D.all_col w),
    fun w=>D.next_site_read src pair.right.1 pair.right.2 (D.all_col w),?_⟩
  · intro w
    have eq:=D.sum_head_only src.1 w ∅ (fun _ _ l _=>by rw [src.2.1] at l;omega)
    exact eq.trans (Finset.sum_empty)
  · intro w
    have inside (x : I) (ax : D.active x) (lt : D.level x<D.level k) (_live : w x≠0) :
        x∈({z,u,v} : Finset I):=by
      by_cases h:D.level x=0
      · simp [src.2.2 x ax h]
      · rcases pair.cover x ax (by omega) with eq|eq <;> simp [eq]
    rw [mat_apply,D.sum_head_only ak w _ inside]
    simp [zu,zv,pair.ne,add_assoc]

omit [Fintype I] [DecidableEq I] in
/-- A row fed at true height two takes an actual nonzero tap from at
least one of the height-one pair (not necessarily both). -/
theorem front_pair_feeds {u v k : I} (pair : D.PairAt 1 u v)
    (ak : D.active k) (lk : D.level k=2) (walk : Arrives N 2 k) : N k u≠0 ∨ N k v≠0 := by
  obtain ⟨i,tap,wi⟩:=walk
  obtain ⟨ai,lt⟩:=D.raises k i ak tap
  have early : 1≤D.level i:=D.arrival_level ai wi
  rcases pair.cover i ai (by omega) with rfl|rfl
  · exact Or.inl tap
  · exact Or.inr tap

omit [DecidableEq I] in
theorem front_after_read {z u v k i : I} (src : D.Alone 0 z) (pair : D.PairAt 1 u v)
    (middle : D.Alone 2 k) (ai : D.active i) (li : D.level i=3) (w : I→K)
    (z0 : w z=0) (u0 : w u=0) (v0 : w v=0) : (N *ᵥ w) i=N i k*w k := by
  apply D.next_site_read middle ai li
  intro j aj live
  by_contra! small
  by_cases h:D.level j=0
  · exact live ((congrArg w (src.2.2 j aj h)).trans z0)
  · rcases pair.cover j aj (by omega) with eq|eq
    · exact live ((congrArg w eq).trans u0)
    · exact live ((congrArg w eq).trans v0)

end RKResearch.Certified.GradedPathHeight.Profile
