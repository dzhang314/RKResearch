module
public import ERK12WidthEighteenMinimumExteriorHeadRead
public import ERK12WidthEighteenMinimumActiveRawDistinct
public import ERK12WidthEighteenMinimumLostOriginGaussian
public import ERK12WidthEighteenMinimumProtectedAligned
public import RKCert.ReviewedNative.NativeLiveCore
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

theorem minimum_internal_h_of_actual_raw {i : Fin 18} (origin : i≠0) (raw : b i=0)
    (active : quadraticSeed A b i≠0) : minimumInternalH A b i≠0 := by
  simpa [minimumInternalH,ghostRestrictRow,minimumInternalMaskWeights,origin,raw] using active

theorem minimum_silent_raw_score_space_le_ghost :
    scoreSpace K (minimumSilentRawSites A b)≤ ghostSpace b := by
  intro v hv
  apply mem_ghostSpace.mpr
  intro i
  by_cases raw : b i=0
  · rw [raw,zero_mul]
  · rw [mem_score_space.mp hv i (fun yes=>raw ((mem_minimumSilentRawSites i).mp yes).2.1),mul_zero]

/-- The only preterminal living head, if exterior, is the earlier
unit peer. Every exterior raw head is truly active with a distinct
raw clock. In the all-raw core shape no such clock can be unit. -/
theorem actual_minimum_two_unit_exterior_heads_injective
    (strict : ∀ i k,i≤ k→ A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t j : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    (peers : minimumLivingUnit A b={t,j})
    {U : Submodule K (Fin 18→ K)} {w : Fin 18→ K} (Head : MinimumLiveHead A 2 U w)
    (quartic : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (pair : Prop) (coreRaw : ¬pair→ U≤ ghostSpace b)
    (covered : ∀ i,live U i ↔ i∈minimumSilentRawSites A b∨(pair∧(i=j∨i=t))) :
    Set.InjOn (nodes A) {i | i< Fin.last 17 ∧ ¬live U i ∧ w i≠0} := by
  intro a aa z zz same
  obtain ⟨aBefore,aOutside,aSeen⟩ := aa
  obtain ⟨zBefore,zOutside,zSeen⟩ := zz
  have rawActive {i : Fin 18} (outside : ¬live U i) (seen : w i≠0) (raw : b i=0) :
      minimumInternalH A b i≠0 := by
    have i0 : i≠0 := by
      intro iz
      have zero : w 0=0 := origin_zeroSpace strict 4 quartic
      exact seen (by rw [iz]; exact zero)
    apply minimum_internal_h_of_actual_raw i0 raw
    intro no
    exact outside ((covered i).mpr (Or.inl ((mem_minimumSilentRawSites i).mpr ⟨i0,raw,no⟩)))
  have livingPeer {i : Fin 18} (early : i< Fin.last 17) (seen : w i≠0) (alive : b i≠0) :
      i=j ∧ nodes A i=1 := by
    have one : nodes A i=1 := by
      by_contra notOne
      exact seen (F.pure_off_unit (zeroSpace_mono A (by decide : 4≤ 6) quartic) alive notOne)
    have atPeer : i∈minimumLivingUnit A b :=
      Finset.mem_filter.mpr ⟨mem_physicalLivingSites.mpr alive,one⟩
    rw [peers] at atPeer
    have hit : i=t∨i=j := by simpa using atPeer
    refine ⟨hit.resolve_left ?_,one⟩
    intro eq
    rw [eq,P.lastPhysical] at early
    exact (lt_irrefl _ early)
  have mixed {i k : Fin 18} (kEarly : k< Fin.last 17)
      (iOutside : ¬live U i) (kOutside : ¬live U k)
      (iSeen : w i≠0) (kSeen : w k≠0) (iRaw : b i=0) (kLive : b k≠0)
      (clocks : nodes A i=nodes A k) : False := by
    obtain ⟨kj,unit⟩ := livingPeer kEarly kSeen kLive
    have notPair : ¬pair := fun yes=>kOutside ((covered k).mpr (Or.inr ⟨yes,Or.inl kj⟩))
    exact actual_minimum_raw_core_raw_active_nonunit strict ho f6 last D F Head
      (coreRaw notPair) quiet (rawActive iOutside iSeen iRaw) (clocks.trans unit)
  by_cases ar : b a=0
  · by_cases zr : b z=0
    · exact actual_minimum_quiet_raw_active_distinct strict ho F Head quiet
        (rawActive aOutside aSeen ar) (rawActive zOutside zSeen zr) same
    · exact (mixed zBefore aOutside zOutside aSeen zSeen ar zr same).elim
  · by_cases zr : b z=0
    · exact (mixed aBefore zOutside aOutside zSeen aSeen zr ar same.symm).elim
    · exact (livingPeer aBefore aSeen ar).1.trans (livingPeer zBefore zSeen zr).1.symm

/-- The only possible zero-clock exterior dormant is physical origin.
Numerical origin alone is not enough: a true living score would be
a root of the exact six-clock Gaussian model and an internal raw
silent score already belongs to the core. -/
theorem actual_minimum_lost_origin_exterior_dormant_zero
    (strict : ∀ i k,i≤ k→ A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (lost : b 0=0)
    {U : Submodule K (Fin 18→ K)} {w : Fin 18→ K} (Head : MinimumLiveHead A 2 U w)
    (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (covered : ∀ i∈minimumSilentRawSites A b,live U i)
    (i : Fin 18) (outside : ¬live U i) (dormant : w i=0) (clock : nodes A i=0) :
    i=0 := by
  by_contra origin
  by_cases raw : b i=0
  · have active : quadraticSeed A b i≠0 := by
      intro zero
      exact outside (covered i ((mem_minimumSilentRawSites i).mpr ⟨origin,raw,zero⟩))
    exact actual_minimum_head_nonzero_on_internal_raw_active strict ho f6 F Head quiet
      (minimum_internal_h_of_actual_raw origin raw active) dormant
  · have off : nodes A i≠1 := by rw [clock]; exact zero_ne_one
    have atSite : i∈minimumLivingOffUnit A b :=
      Finset.mem_filter.mpr ⟨mem_physicalLivingSites.mpr raw,off⟩
    have zeroRoot := ((actual_minimum_lost_origin_gaussian_grid strict ho f6 last D F lost).2 0).mpr
      (Finset.mem_image.mpr ⟨i,atSite,clock⟩)
    rw [minimum_legendre_six_eval] at zeroRoot
    norm_num at zeroRoot

#print axioms actual_minimum_two_unit_exterior_heads_injective
#print axioms actual_minimum_lost_origin_exterior_dormant_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
