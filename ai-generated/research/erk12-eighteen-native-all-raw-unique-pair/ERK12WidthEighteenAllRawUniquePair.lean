module
public import ERK12WidthEighteenAllRawCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A unique repeated pair of physical living rows, not merely
one repeated score. Uses the actual eight-on-seven clock census. -/
theorem actual_sharp_all_raw_unique_live_pair
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    ∃ i j : Fin 18, i≠j ∧ b i≠0 ∧ b j≠0 ∧ reflectedClock A i=reflectedClock A j ∧
      ∀ k l : Fin 18,b k≠0 → b l≠0 → reflectedClock A k=reflectedClock A l →
        k=l ∨ (k=i ∧ l=j) ∨ (k=j ∧ l=i) := by
  classical
  let S := physicalLivingSites b
  let Y := reflectedClock A
  obtain ⟨_,eight,seven,_⟩ := actual_sharp_all_raw_census strict ho f6 allRaw
  obtain ⟨_,i,j,ne,bi,bj,same⟩ := actual_width18_sharp_requires_spill_and_live_peers strict ho f6
  have keepJ : j∈S.erase i := Finset.mem_erase.mpr ⟨ne.symm,mem_physicalLivingSites.mpr bj⟩
  have img : (S.erase i).image Y=S.image Y := by
    apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
    intro c hc
    obtain ⟨k,live,atK⟩ := Finset.mem_image.mp hc
    by_cases ki : k=i
    · subst k
      exact Finset.mem_image.mpr ⟨j,keepJ,same.symm.trans atK⟩
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨ki,live⟩,atK⟩
  have card : (S.erase i).card=7 := by
    rw [Finset.card_erase_of_mem (mem_physicalLivingSites.mpr bi)]
    exact show S.card-1=7 from by rw [show S.card=8 from eight]
  have post := Finset.card_image_iff.mp
    (show ((S.erase i).image Y).card=(S.erase i).card from by rw [img,card];exact seven)
  refine ⟨i,j,ne,bi,bj,same,?_⟩
  intro k l bk bl eq
  by_cases ki : k=i
  · subst k
    by_cases li : l=i
    · exact Or.inl li.symm
    · have lj := post (Finset.mem_erase.mpr ⟨li,mem_physicalLivingSites.mpr bl⟩)
          keepJ (eq.symm.trans same)
      exact Or.inr (Or.inl ⟨rfl,lj⟩)
  · have keepK : k∈S.erase i := Finset.mem_erase.mpr ⟨ki,mem_physicalLivingSites.mpr bk⟩
    by_cases li : l=i
    · subst l
      exact Or.inr (Or.inr ⟨post keepK keepJ (eq.trans same),rfl⟩)
    · exact Or.inl (post keepK (Finset.mem_erase.mpr
        ⟨li,mem_physicalLivingSites.mpr bl⟩) eq)

#print axioms actual_sharp_all_raw_unique_live_pair

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
