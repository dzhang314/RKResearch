module

public import RKCert.ReviewedNative.GradedPathHeightWindows

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
open scoped BigOperators Matrix
variable {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
variable {N : Matrix I I R} {b : I→R} (D : Profile N b 7)

/-- A genuine column starts at height three. Sum over the five
singleton original suffix sites, written in descending height order. -/
theorem five_suffix_sum (s : Fin 5→I) (atS : ∀ i,D.Alone (7-i.val) (s i))
    (all : ∀ i,D.active i) {x : I→R} (support : D.Col 3 x) (w : I→R) :
    w ⬝ᵥ x=∑ j,w (s j)*x (s j) := by
  classical
  have inj : Function.Injective s:=by
    intro i j eq
    have h:=(atS i).2.1.symm.trans ((congrArg D.level eq).trans (atS j).2.1)
    apply Fin.ext
    have hi:=i.isLt
    have hj:=j.isLt
    omega
  have lim : ∑ i ∈ Finset.univ.image s,w i*x i=∑ i,w i*x i:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ outside
    by_cases z : x i=0
    · rw [z,mul_zero]
    · have le:=support i (all i) z
      have hi:=D.bound i (all i)
      let k : Fin 5:=⟨7-D.level i,by omega⟩
      have hk : D.level i=7-k.val:=by change D.level i=7-(7-D.level i);omega
      exact (outside (Finset.mem_image.mpr ⟨k,Finset.mem_univ k,((atS k).2.2 i (all i) hk).symm⟩)).elim
  exact lim.symm.trans (Finset.sum_image (fun _ _ _ _ eq=>inj eq))

end RKResearch.Certified.GradedPathHeight.Profile
