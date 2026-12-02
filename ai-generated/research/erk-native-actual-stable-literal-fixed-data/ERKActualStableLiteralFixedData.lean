module

public import ERKActualFixedLobattoGrid
public import ERKActualStableQuadraticSingleton
public import ERKStableTwoHeadPhysicalPairs
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Fixed literal stable data before any chronological reverse read -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse RKCert.OneEscape FixedLobattoDoubling
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

structure StableLiteralFixedData
    (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (U : Submodule K (Fin 18→K)) (w : Fin 18→K) (t : Fin 18) : Prop where
  grid : FixedLobattoGrid A b t
  lowCore : U≤zeroSpace A 4
  quartic : w∈zeroSpace A 4
  backBand : LowReverseBand A b
  headFive : (physicalWeightedClocks (nodes A) (fun i=>b i*w i)).card=5
  counts : ∀ a∈physicalWeightedClocks (nodes A) b,
    (physicalLivingClockSlice (nodes A) b a).card=
      (if a∈physicalWeightedClocks (nodes A) (fun i=>b i*w i) then 2 else 1)
  first : ∀ a,physicalClockPool (nodes A) (fun i=>b i*w i) a=0
  second : ∀ a∈physicalWeightedClocks (nodes A) (fun i=>b i*w i),
    physicalClockPool (nodes A) (fun i=>b i*w i^2) a≠0
  mixed : ∀ a,physicalClockPool (reflectedClock A) (fun i=>quadraticSeed A b i*w i) a=0
  singleton : ∃ a : K, ∀ i,reflectedClock A i≠a → quadraticSeed A b i=0

/-- The genuine stable two-head chart and literal marker give all
paired scores, low backward room, and singleton quadratic mixed
data before any chronology of original living or foreign rows. -/
theorem actual_stable_literal_fixed_data
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (aligned : firstSeed A b=0) (room : 15≤finrank K (treeSpace A 7))
    (twelve : (physicalWeightSites b).card=12)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (u3 : finrank K U=3) (stable : U.map (diag (nodes A))≤U)
    (raw : U≤(diag b).ker)
    (five : zeroSpace A 5=chain (diag (nodes A)) U w 2)
    (six : zeroSpace A 6=chain (diag (nodes A)) U w 3)
    (gain : zeroSpace A 5<zeroSpace A 6)
    (sameRaw : zeroSpace A 6 ⊓ (diag b).ker≤U)
    {t : Fin 18} (live : b t≠0) (unit : nodes A t=1)
    (axis : coordinate (K:=K) t∈treeSpace A 6)
    {u : Fin 18→K} (uU : u∈U)
    (marker : ∀ i,nodes A i*interiorQuintic (nodes A i)=coordinate (K:=K) t i+u i) :
    StableLiteralFixedData A b U w t := by
  have grid := actual_fixed_lobatto_grid_of_literal_marker ho live unit (raw uU) marker
  obtain ⟨quartic,headFive,counts,headFirst,headPair⟩ := actual_stable_two_head_exact_living_pairs
    strict ho (by decide) stable u3 five six gain sameRaw twelve grid.originalSeven grid.allScores
  have w4 : w∈zeroSpace A 4 := by
    rw [quartic]
    change w∈U⊔K∙((diag (nodes A)^0) w)
    rw [pow_zero,Module.End.one_eq_id,LinearMap.id_apply]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have U4 : U≤zeroSpace A 4 := by
    rw [quartic]
    exact le_sup_left
  have adj := actual_low_reverse_band_of_grade_seven_room strict ho aligned room
  have mixed := actual_zero_numerator_lobatto_mixed_pools ho stable U4 w4 live axis uU marker
  have pairCount (a : K) (active : a∈physicalWeightedClocks (nodes A) (fun i=>b i*w i)) :
      (physicalLivingClockSlice (nodes A) b a).card=2 := by
    obtain ⟨i,ci,tap⟩ := mem_physical_weighted_clocks.mp active
    have al := mem_physical_weighted_clocks.mpr ⟨i,ci,(mul_ne_zero_iff.mp tap).1⟩
    rw [counts a al,ite_eq_left active]
  have single := actual_stable_quartic_paired_quadratic_singleton ho adj w4 headFive pairCount
    headFirst grid.allScores mixed
  have second : ∀ a∈physicalWeightedClocks (nodes A) (fun i=>b i*w i),
      physicalClockPool (nodes A) (fun i=>b i*w i^2) a≠0 := by
    intro a ah
    obtain ⟨_,_,_,_,_,score⟩ := headPair a ah
    exact score
  refine ⟨grid,U4,w4,adj,headFive,counts,headFirst,second,mixed,?_⟩
  by_cases support : ∃ i,quadraticSeed A b i≠0
  · obtain ⟨i,hi⟩ := support
    let a := reflectedClock A i
    have ha : a∈physicalWeightedClocks (reflectedClock A) (quadraticSeed A b) :=
      mem_physical_weighted_clocks.mpr ⟨i,rfl,hi⟩
    refine ⟨a,fun j off=>?_⟩
    by_contra active
    exact off (Finset.card_le_one_iff.mp single
      (mem_physical_weighted_clocks.mpr ⟨j,rfl,active⟩) ha)
  · refine ⟨0,fun i _=>?_⟩
    by_contra active
    exact support ⟨i,active⟩

#print axioms actual_stable_literal_fixed_data

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
