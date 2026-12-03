module

public import RKCert.ReviewedNative.GradedPathHeightSparseDonors

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {N : Matrix I I K} {b : I→K} {H : ℕ} {D : Profile N b H}
variable {z j i q : I}

omit [Fintype I] [DecidableEq I] in
theorem at_two_donors (source : D.Alone 0 z) (head : D.Alone 1 j) (active : D.active i)
    (lev : D.level i=2) {k : I} (hit : N i k≠0) : k=z ∨ k=j := by
  obtain ⟨ak,lt⟩:=D.raises i k active hit
  by_cases zero : D.level k=0
  · exact Or.inl (source.2.2 k ak zero)
  · exact Or.inr (head.2.2 k ak (by omega))

theorem sum_at_two (source : D.Alone 0 z) (head : D.Alone 1 j) (active : D.active i)
    (lev : D.level i=2) : (N *ᵥ 1) i=N i z+N i j := by
  have dist : z≠j:=by intro eq;have a:=source.2.1;have bq:=head.2.1;rw [eq] at a;omega
  change (∑ k,N i k*(1:I→K) k)=_
  simp only [Pi.one_apply,mul_one]
  calc
    _ = ∑ k ∈ {z,j}, N i k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ none
      by_contra hit
      rcases at_two_donors source head active lev hit with rfl|rfl
      · exact none (Finset.mem_insert_self _ _)
      · exact none (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    _ = _ := by simp [dist]

theorem equal_two_donor_rows (source : D.Alone 0 z) (head : D.Alone 1 j)
    (ai : D.active i) (li : D.level i=2) (aq : D.active q) (lq : D.level q=2)
    (sum : (N *ᵥ 1) i=(N *ᵥ 1) q) (first : N i j=N q j) : N i=N q := by
  rw [sum_at_two source head ai li,sum_at_two source head aq lq,first] at sum
  have base := add_right_cancel sum
  funext k
  by_cases iz : k=z
  · simpa only [iz] using base
  by_cases ij : k=j
  · simpa only [ij] using first
  have zero {v : I} (act : D.active v) (lev : D.level v=2) : N v k=0:=by
    by_contra hit
    exact (at_two_donors source head act lev hit).elim iz ij
  exact (zero ai li).trans (zero aq lq).symm

end RKResearch.Certified.GradedPathHeight.Profile
