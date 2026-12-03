module

public import RKCert.ReviewedNative.GradedPathHeightWindows

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
variable {N : Matrix I I R} {b : I→R} {H m : ℕ} (D : Profile N b H)

/-- A genuine output row supported through height m sees precisely the given
singleton prefix. The row may vanish on any of the selected stages. -/
theorem singleton_prefix_sum (s : Fin (m+1)→I) (atS : ∀ i,D.Alone i.val (s i))
    {r : I→R} (hr : D.Row m r) (v : I→R) : r ⬝ᵥ v=∑ j,r (s j)*v (s j) := by
  classical
  have inj : Function.Injective s:=by
    intro i j e
    apply Fin.ext
    exact (atS i).2.1.symm.trans ((congrArg D.level e).trans (atS j).2.1)
  have lim : ∑ j ∈ Finset.univ.image s,r j*v j = ∑ j,r j*v j:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ outside
    by_cases z : r j=0
    · rw [z,zero_mul]
    · obtain ⟨a,le⟩:=hr j z
      let k : Fin (m+1):=⟨D.level j,by omega⟩
      exact (outside (Finset.mem_image.mpr ⟨k,Finset.mem_univ k,((atS k).2.2 j a rfl).symm⟩)).elim
  exact lim.symm.trans (Finset.sum_image (fun _ _ _ _ eq=>inj eq))

end RKResearch.Certified.GradedPathHeight.Profile
