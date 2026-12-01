module
public import ERK12WidthEighteenMinimumPlacedMasks
public import ERK12WidthEighteenMinimumPeerHActive
public import ERK12WidthEighteenMinimumLateNonunitFilters
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- Measured data on the five nonterminal members of the literal
final six. The reflected clocks are the original tableau clocks. -/
structure MinimumLiteralLateGeometry (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→ K) : Prop where
  active : ∀ i : Fin 18,12 ≤ i.val → i< Fin.last 17 → quadraticSeed A b i≠0
  distinct : Set.InjOn (reflectedClock A) {i | 12 ≤ i.val ∧ i< Fin.last 17}

/-- Completely original five-site activity and distinctness.
There is no deleted row and the only final clock that need not
be distinct from these five is the terminal (excluded here). -/
theorem actual_minimum_lost_origin_late_geometry_of_masks
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t j : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    (peers : minimumLivingUnit A b={t,j})
    {U : Submodule K (Fin 18→ K)} {w : Fin 18→ K} (Head : MinimumLiveHead A 2 U w)
    (split : zeroSpace A 4=U⊔K∙w) (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (hasPair : Prop)
    (form : U=scoreSpace K (minimumSilentRawSites A b)⊔
      (if hasPair then K∙minimumUnitPairMask K j t else ⊥))
    (count : (minimumSilentRawSites A b).card+(if hasPair then 1 else 0)=3)
    (bank : MinimumThreeMaskBank A U)
    (covered : ∀ i,live U i ↔ i∈minimumSilentRawSites A b∨(hasPair∧(i=j∨i=t)))
    (early : ∀ i∈bank.sources,1 ≤ i.val ∧ i.val ≤ 4) :
    MinimumLiteralLateGeometry A b := by
  classical
  have spanInside : K∙w≤ zeroSpace A 4 := le_sup_right.trans split.ge
  have quartic : w∈zeroSpace A 4 := spanInside (Submodule.mem_span_singleton_self _)
  have exterior {i : Fin 18} (late : 12 ≤ i.val) (pre : i< Fin.last 17) : ¬live U i := by
    intro live
    have q := (early i (bank.coveredBeforeTerminal i pre live)).2
    omega
  have rawH {i : Fin 18} (late : 12 ≤ i.val) (pre : i< Fin.last 17) (raw : b i=0) :
      quadraticSeed A b i≠0 := by
    have notOrigin : i≠0 := by
      intro eq
      rw [eq] at late
      exact (by decide : ¬(12:ℕ)≤ (0:Fin 18).val) late
    intro silent
    exact exterior late pre ((covered i).mpr (Or.inl
      ((mem_minimumSilentRawSites i).mpr ⟨notOrigin,raw,silent⟩)))
  have rawMark {i : Fin 18} (late : 12 ≤ i.val) (pre : i< Fin.last 17) (raw : b i=0) :
      minimumInternalH A b i≠0 := by
    apply minimum_internal_h_of_actual_raw _ raw (rawH late pre raw)
    intro eq
    rw [eq] at late
    exact (by decide : ¬(12:ℕ)≤ (0:Fin 18).val) late
  have atPeer {i : Fin 18} (late : 12 ≤ i.val) (pre : i< Fin.last 17)
      (alive : b i≠0) (unit : nodes A i=1) : i=j ∧ ¬hasPair := by
    have mem : i∈minimumLivingUnit A b := by
      simp only [minimumLivingUnit,Finset.mem_filter,mem_physicalLivingSites]
      exact ⟨alive,unit⟩
    rw [peers] at mem
    have now : i=t∨i=j := by simpa using mem
    have notLast : i≠t := by
      intro eq
      have earlier := pre
      rw [eq,P.lastPhysical] at earlier
      exact lt_irrefl _ earlier
    have eq := now.resolve_left notLast
    exact ⟨eq,fun yes=>exterior late pre ((covered i).mpr (Or.inr ⟨yes,Or.inl eq⟩))⟩
  have active {i : Fin 18} (late : 12 ≤ i.val) (pre : i< Fin.last 17) :
      quadraticSeed A b i≠0 := by
    by_cases raw : b i=0
    · exact rawH late pre raw
    · by_cases unit : nodes A i=1
      · obtain ⟨eq,noPair⟩ := atPeer late pre raw unit
        have three : (minimumSilentRawSites A b).card=3 := by
          simpa only [if_neg noPair,add_zero] using count
        rw [eq]
        exact actual_minimum_two_unit_raw_core_peer_h_active strict ho f6 D F peers
          Head quiet quartic three
      · exact actual_minimum_late_living_nonunit_h_ne_zero strict ho P F late raw unit
  have mixed {i k : Fin 18} (li : 12 ≤ i.val) (lk : 12 ≤ k.val)
      (pi : i< Fin.last 17) (pk : k< Fin.last 17) (ri : b i=0) (bk : b k≠0)
      (eq : nodes A i=nodes A k) : False := by
    by_cases unit : nodes A k=1
    · obtain ⟨_,noPair⟩ := atPeer lk pk bk unit
      have rawCore : U≤ ghostSpace b := by
        rw [form,if_neg noPair,sup_bot_eq]
        exact minimum_silent_raw_score_space_le_ghost
      exact actual_minimum_raw_core_raw_active_nonunit strict ho f6 last D F Head rawCore
        quiet (rawMark li pi ri) (eq.trans unit)
    · exact actual_minimum_late_nonunit_mixed_pair_false strict ho P F lk li bk ri unit eq.symm
        (rawH li pi ri)
  refine ⟨fun _ li pi=>active li pi,?_⟩
  intro i hi k hk reflected
  obtain ⟨li,pi⟩ := hi
  obtain ⟨lk,pk⟩ := hk
  have eq : nodes A i=nodes A k := by
    change (1:K)-nodes A i=1-nodes A k at reflected
    linear_combination -reflected
  by_cases ri : b i=0
  · by_cases rk : b k=0
    · exact actual_minimum_quiet_raw_active_distinct strict ho F Head quiet
        (rawMark li pi ri) (rawMark lk pk rk) eq
    · exact (mixed li lk pi pk ri rk eq).elim
  · by_cases rk : b k=0
    · exact (mixed lk li pk pi rk ri eq.symm).elim
    · by_cases unit : nodes A i=1
      · exact (atPeer li pi ri unit).1.trans (atPeer lk pk rk (eq.symm.trans unit)).1.symm
      · exact minimum_delayed_distinct_living_off_unit ho D F ri rk unit eq

#print axioms actual_minimum_lost_origin_late_geometry_of_masks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
