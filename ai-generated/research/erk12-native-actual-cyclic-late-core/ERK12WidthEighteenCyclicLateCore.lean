module

public import ERK12WidthEighteenCyclicSmallPhysicalReads
public import ERK12WidthEighteenCyclicRawDichotomy
public import ERK12WidthEighteenMinimumNoDeadSource

@[expose] public section

/-! # Chronological exclusion of an actually late quiet raw core site -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- In the visible stable cyclic branch, no original physical stage
from one-based row thirteen onward is simultaneously raw and null
for the first reflected residual. Only the latest such actual row
is used. Its column is fully absent, not just a pooled clock read. -/
theorem actual_minimum_cyclic_visible_no_late_null_raw
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) {i : Fin 18}
    (late : 12 ≤ i.val) (raw : b i=0) (quiet : firstSeed A b i=0) : False := by
  classical
  let a := cyclicInternalNullWeights A b
  let S := physicalZeroSites a
  have i0 : i≠0 := by
    intro e
    have vz : i.val=0 := congrArg Fin.val e
    omega
  have hi : i∈S := mem_physicalZeroSites.mpr
    ((cyclic_internal_null_weights_zero i).mpr ⟨i0,raw,quiet⟩)
  let k := S.max' ⟨i,hi⟩
  have hk : k∈S := Finset.max'_mem _ _
  have kLate : 12 ≤ k.val := late.trans (Finset.le_max' S i hi)
  obtain ⟨k0,bk,gk⟩ := (cyclic_internal_null_weights_zero k).mp (mem_physicalZeroSites.mp hk)
  have coreAxis := actual_minimum_cyclic_internal_null_axis strict ho f6 nonaligned noEigen escape
    M.head k0 bk gk
  let v := mat A (coordinate (K:=K) k)
  let h := diag b v
  have v6 : v∈zeroSpace A 6 := mat_zeroSpace ho 5 (by decide) (M.head.inside coreAxis)
  have ann : h∈annih (treeSpace A 5) :=
    paid_pure_weighted_image (m:=6) (n:=5) ho (by decide) (Submodule.mem_map_of_mem v6)
  have early (j : Fin 18) (before : j≤k) : v j=0 := by
    change row (A j) (coordinate (K:=K) k)=0
    rw [row_coordinate,strict _ _ before]
  let tail : Finset (Fin 18) := Finset.univ.filter (fun j=>12 < j.val)
  have tailCount : tail.card=5 := by decide
  have short : (HeadFiber.physicalSupport h).card≤5 := by
    rw [←tailCount]
    apply Finset.card_le_card
    intro j hj
    by_cases lateJ : 12 < j.val
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lateJ⟩
    · have before : j≤k := by change j.val≤k.val; omega
      exact False.elim ((HeadFiber.mem_physicalSupport j).mp hj (by
        change b j*v j=0
        rw [early j before,mul_zero]))
  have deadB := actual_minimum_cyclic_short_fifth_annihilator_zero strict ho f6
    nonaligned noEigen escape ann short
  have vRaw : v∈ghostSpace b := LinearMap.mem_ker.mpr deadB
  have vU : v∈U := by rw [←M.sixRaw]; exact Submodule.mem_inf.mpr ⟨v6,vRaw⟩
  rw [M.physicalCore] at vU
  have dead : v=0 := by
    funext j
    change v j=0
    by_cases before : j≤k
    · exact early j before
    · have act : a j≠0 := fun z=>before (Finset.le_max' S j (mem_physicalZeroSites.mpr z))
      exact (mul_eq_zero.mp (mem_ghostSpace.mp vU j)).resolve_left act
  exact actual_width_eighteen_dead_raw_column_false strict ho k bk dead

#print axioms actual_minimum_cyclic_visible_no_late_null_raw

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
