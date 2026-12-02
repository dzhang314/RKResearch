module

public import ERK12WidthEighteenAlignedStableSevenSmallSupport
public import ERK12WidthEighteenAlignedStableSevenRawPool
public import ERK12WidthEighteenSaturatedPaidTail

@[expose] public section

/-! # Saturating the actual stable-seven late raw suffix by a linear paid retraction -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- All discarded directions are true pure quintics supported on
original zero-output rows, not just formal directions of a quotient. -/
def StableSevenRetractionKernel (Q : SharpPaidRetraction A b) : Prop :=
  ∀ v, Q.project v = 0 →
    v ∈ (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K))

omit [CharZero K] in
theorem paid_retraction_membership_iff {Q : SharpPaidRetraction A b}
    {E : Submodule K (Fin 18 → K)} (pure : ∀ v, Q.project v = 0 → v ∈ E)
    (v : Fin 18 → K) : Q.project v ∈ E ↔ v ∈ E := by
  have residual : v - Q.project v ∈ E := by
    apply pure
    rw [map_sub,Q.idempotent,sub_self]
  constructor
  · intro good
    simpa only [sub_add_cancel] using E.add_mem residual good
  · intro good
    simpa only [sub_sub_cancel] using E.sub_mem good residual

omit [CharZero K] in
private theorem stable_seven_retained_cut {Q : SharpPaidRetraction A b}
    (seven : (physicalZeroSites b).card = 7) :
    ∃ cut, SharpRetainedCut Q.kept cut := by
  have total := physical_zero_live_count b
  have count : (physicalLivingSites b).card = 11 := by omega
  have allLive : physicalLivingSites b ⊆ Q.kept :=
    fun _ hello => Q.living_kept (mem_physicalLivingSites.mp hello)
  have budget := Finset.card_le_card allLive
  obtain ⟨r,rQ,five⟩ := exists_retained_cut_of_card Q.kept 5 (by omega)
  refine ⟨r,rQ,five,?_,?_⟩
  · intro equal
    have q : retainedAtOrAfter Q.kept r = Q.kept := by
      ext i
      rw [mem_retainedAtOrAfter,equal]
      simp
    have six := retainedAtOrAfter_card rQ
    rw [q,five] at six
    omega
  · by_contra! later
    have dis : retainedAfter Q.kept r ⊆ retainedAfter Finset.univ penultimate18 := by
      intro i hi
      exact mem_retainedAfter.mpr ⟨Finset.mem_univ _,later.trans_lt (mem_retainedAfter.mp hi).2⟩
    have card : (retainedAfter (Finset.univ : Finset (Fin 18)) penultimate18).card = 1 := by decide
    have bound := Finset.card_le_card dis
    rw [five,card] at bound
    omega

private theorem stable_seven_local_kernel_pure
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (last : LastActive b t)
    (first : firstSeed A b = 0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7) (Q : SharpPaidRetraction A b)
    {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {v : Fin 18 → K} (zero : sharpRetainedTailProject Q cut v = 0) :
    v ∈ (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) := by
  obtain ⟨support,pool⟩ := (latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) v).mp zero
  have raw : v ∈ ghostSpace b := mem_ghostSpace.mpr (fun i => by
    by_cases bi : b i = 0
    · rw [bi,zero_mul]
    · rw [support i (fun hi => bi (mem_sharpRetainedRawTail.mp hi).2.2),mul_zero])
  have anchor : v 0 = 0 := support _ (fun h => C.nonOrigin
    (le_antisymm (mem_sharpRetainedRawTail.mp h).2.1 (Fin.zero_le _)))
  exact Submodule.mem_inf.mpr
    ⟨(actual_minimum_aligned_stable_seven_raw_F5_iff_pools strict ho f6 last
        first same seven raw anchor).mpr pool,raw⟩

private theorem stable_seven_local_kernel_advance
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (last : LastActive b t)
    (first : firstSeed A b = 0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7) (Q : SharpPaidRetraction A b)
    (old : StableSevenRetractionKernel Q) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {v : Fin 18 → K} (zero : sharpRetainedTailProject Q cut v = 0) :
    sharpRetainedTailProject Q cut (Q.project (mat A v)) = 0 := by
  let w := Q.project (mat A v)
  have inFive := (Submodule.mem_inf.mp (stable_seven_local_kernel_pure strict ho f6 last
    first same seven Q C zero)).1
  have inSix : mat A v ∈ zeroSpace A 6 := mat_zeroSpace ho 5 (by decide) inFive
  have inW : w ∈ zeroSpace A 6 := (paid_retraction_membership_iff
    (fun x hx => zeroSpace_mono A (by decide : 5 ≤ 6) (Submodule.mem_inf.mp (old x hx)).1)
    (mat A v)).mpr inSix
  have fromCut := ((latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) v).mp zero).1
  have start : LateAt cut.val v := by
    intro i hi
    apply fromCut i
    intro there
    have comparison : (cut : ℕ) ≤ i.val := (mem_sharpRetainedRawTail.mp there).2.1
    omega
  have support (i : Fin 18) (absent : i ∉ retainedAfter Q.kept cut) : w i = 0 := by
    by_cases kept : i ∈ Q.kept
    · have le : i ≤ cut := le_of_not_gt (fun later => absent (mem_retainedAfter.mpr ⟨kept,later⟩))
      apply Q.chronological
      intro j ji
      apply (start.mat strict) j
      have vj : (j : ℕ) ≤ cut.val := ji.trans le
      omega
    · exact Q.support _ _ kept
  have raw : w ∈ ghostSpace b := actual_minimum_stable_seven_small_pure_support_raw
    strict ho f6 last.live (last.node_eq_one strict first) same seven inW
    (C.five.le.trans (by decide : 5 ≤ 6)) support
  have pool := (actual_minimum_aligned_stable_seven_raw_E6_iff_pools strict ho f6 last
    first same seven raw).mp (zeroSpace_le_treeSpace A 6 inW)
  apply (latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) w).mpr
  refine ⟨fun i off => ?_,pool⟩
  by_cases bi : b i = 0
  · apply support
    intro later
    obtain ⟨kept,le⟩ := mem_retainedAfter.mp later
    exact off (mem_sharpRetainedRawTail.mpr ⟨kept,le.le,bi⟩)
  · exact (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left bi

/-- One may saturate the last six retained original positions by
the actual latest-clock paid retraction. Its kernel is genuine
grade-five raw, all living positions remain, and the remaining raw
tail sites have active h and pairwise distinct reflected clocks.
No Runge–Kutta order is claimed for the reduced linear operator. -/
theorem actual_minimum_aligned_stable_seven_saturated_retraction
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (last : LastActive b t)
    (first : firstSeed A b = 0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7) :
    ∃ Q : SharpPaidRetraction A b, StableSevenRetractionKernel Q ∧
      ∃ cut, SaturatedRawTail Q cut := by
  classical
  have start : ∃ n : ℕ, ∃ Q : SharpPaidRetraction A b,
      StableSevenRetractionKernel Q ∧ Q.kept.card = n := by
    let Q : SharpPaidRetraction A b := PhysicalPaidRetraction.identity _ _ _ _
    refine ⟨Q.kept.card,Q,?_,rfl⟩
    intro v z
    change v = 0 at z
    rw [z]
    exact Submodule.zero_mem _
  obtain ⟨Q,old,minimal⟩ := Nat.find_spec start
  obtain ⟨r,C⟩ := stable_seven_retained_cut (Q:=Q) seven
  let S := sharpRetainedRawTail Q r
  have inc : S ⊆ Q.kept := fun _ h => (mem_sharpRetainedRawTail.mp h).1
  have raw : ∀ i ∈ S, b i = 0 := fun _ h => (mem_sharpRetainedRawTail.mp h).2.2
  have advance (v : Fin 18 → K) (_ : ∀ i ∉ Q.kept, v i = 0)
      (kill : sharpRetainedTailProject Q r v = 0) :
      sharpRetainedTailProject Q r (Q.project (mat A v)) = 0 :=
    stable_seven_local_kernel_advance strict ho f6 last first same seven Q old C kill
  have bot : (sharpRetainedTailProject Q r).ker = ⊥ := by
    by_contra nontrivial
    let New := Q.fold S inc raw advance
    have smaller : New.kept.card < Q.kept.card :=
      Q.next_kept_decreases inc nontrivial
    have inheritQ : StableSevenRetractionKernel New := by
      intro v kill
      have lift : Q.project v ∈ (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) :=
        stable_seven_local_kernel_pure strict ho f6 last first same seven Q C kill
      exact (paid_retraction_membership_iff old v).mp lift
    have lower := Nat.find_min' start
      (show ∃ P : SharpPaidRetraction A b, StableSevenRetractionKernel P ∧
        P.kept.card = New.kept.card from ⟨New,inheritQ,rfl⟩)
    omega
  refine ⟨Q,old,r,⟨C,?_,?_⟩⟩
  · intro i hi
    have h := selected_is_latest_of_trivial_projection_kernel bot hi
    exact (mem_localActiveFibre.mp (latestClockRep_member h)).2.2
  · intro i hi j hj sameClock
    have h := selected_is_latest_of_trivial_projection_kernel bot hi
    have g := selected_is_latest_of_trivial_projection_kernel bot hj
    rw [sameClock,g] at h
    exact (Option.some.inj h).symm

#print axioms paid_retraction_membership_iff
#print axioms actual_minimum_aligned_stable_seven_saturated_retraction

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
