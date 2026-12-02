module

public import ERKActualStableLivingZeroFibre
public import ERKActualReverseNormalization
public import RKFixedLobattoReversePrefixExit
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The original zero fibre pays the strict reverse-prefix repeat guard -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Reverse.TwoNode FixedLobattoDoubling
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem one_reflected_iff_original_zero (i : Fin 18) :
    reflectedClock A i=1 ↔ nodes A i=0 := by
  change (1:K)-nodes A i=1 ↔ nodes A i=0
  constructor <;> intro e <;> linear_combination -e

private theorem living_reflected_outside_pair
    (six : 6≤(physicalWeightedClocks (reflectedClock A) b).card) :
    ∃ i,b i≠0 ∧ reflectedClock A i≠0 ∧ reflectedClock A i≠1 := by
  by_contra! no
  have points : physicalWeightedClocks (reflectedClock A) b⊆({0,1}:Finset K) := by
    intro a aa
    obtain ⟨i,e,live⟩ := mem_physical_weighted_clocks.mp aa
    rw [←e,Finset.mem_insert,Finset.mem_singleton]
    by_cases z : reflectedClock A i=0
    · exact Or.inl z
    · exact Or.inr (no i live z)
  have small : (physicalWeightedClocks (reflectedClock A) b).card≤2 :=
    (Finset.card_le_card points).trans Finset.card_le_two
  omega

/-- The only doubled-repeat numerical label is the physical origin
clock. Its fixed-grid guard is paid from the unique live zero-clock
row and the true raw axes belonging to the low pure core. The greatest
nonzero reflected living pivot need not be the penultimate row. -/
theorem actual_fixed_stable_origin_frame
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (grid : FixedLobattoGrid A b t)
    {U : Submodule K (Fin 18→K)} (lowPure : U≤zeroSpace A 4)
    (zero : ActualStableZeroFibre A b U)
    {a : K} {i : Fin 18} (live : b i≠0) (clock : reflectedClock A i=a)
    (greatest : ∀ j,i<j → reflectedClock A j*b j=0) :
    FixedLobattoOriginFrame Fin.revPerm (reflectedClock A) b
      (lowNormalizedResidual A b 1) (mat A.transpose (lowNormalizedResidual A b 1)) a 0 := by
  let y := reflectedClock A
  let d := lowNormalizedResidual A b 1
  let g := mat A.transpose d
  have atOrigin : y 0=1 := (one_reflected_iff_original_zero 0).mpr (original_strict_origin_clock_zero strict)
  have unique (i j : Fin 18) (li : b i≠0) (lj : b j≠0) (ci : y i=1) (cj : y j=1) : i=j :=
    zero.unique i j li lj ((one_reflected_iff_original_zero i).mp ci)
      ((one_reflected_iff_original_zero j).mp cj)
  refine ⟨?_,atOrigin,grid.reflectedSix,mem_physical_weighted_clocks.mpr ⟨i,clock,live⟩,
    grid.fixedReflected,unique,?_,?_⟩
  · intro k k0
    apply Fin.rev_lt_rev.mpr
    exact Fin.pos_iff_ne_zero.mpr k0
  · intro bo a1
    have i0 := unique i 0 live bo (clock.trans a1) atOrigin
    obtain ⟨j,jb,jy0,jy1⟩ := living_reflected_outside_pair grid.reflectedSix
    have j0 : j≠0 := by
      intro eq
      subst j
      exact jy1 atOrigin
    have before : i<j := by rw [i0]; exact Fin.pos_iff_ne_zero.mpr j0
    exact (mul_ne_zero jy0 jb) (greatest j before)
  · intro b0 j j0 jy jb
    have inU := zero.silentAxes b0 j j0 ((one_reflected_iff_original_zero j).mp jy) jb
    have at4 := zeroSpace_le_treeSpace A 4 (lowPure inU)
    have annD : d∈annih (treeSpace A 9) :=
      (annih (treeSpace A 9)).smul_mem _ (reflectedStageRow_annih ho 9 1 (by decide))
    have annG : g∈annih (treeSpace A 8) :=
      annih_map_transpose (mat_treeSpace A 8) (Submodule.mem_map_of_mem annD)
    exact ⟨by simpa only [row_coordinate] using
        mem_annih.mp annD _ (treeSpace_mono A (by decide : 4≤9) at4),
      by simpa only [row_coordinate] using
        mem_annih.mp annG _ (treeSpace_mono A (by decide : 4≤8) at4)⟩

#print axioms actual_fixed_stable_origin_frame

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
