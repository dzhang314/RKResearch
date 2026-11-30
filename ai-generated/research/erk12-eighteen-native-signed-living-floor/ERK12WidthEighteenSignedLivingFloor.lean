module
public import ERK12WidthEighteenLiteralSuffixKernel
public import RKCert.ReviewedNative.ReverseClockGain

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s p : ℕ}

/-- Vanishing of the separate signed mass in every actual clock
fibre. This is a subspace of covectors with no sign restriction. -/
def zeroSignedClockSpace (c : Fin s→K) : Submodule K (Fin s→K) :=
  ⨅ a : K,(clockPoolForm 1 c a).ker

theorem mem_zeroSignedClockSpace {c v : Fin s→K} :
    v∈zeroSignedClockSpace c ↔ ∀ a,clockCharge 1 c v a=0 := by
  simp only [zeroSignedClockSpace,Submodule.mem_iInf,LinearMap.mem_ker,clockPoolForm_apply]

private theorem masked_mass (c v : Fin s→K) (a x : K) :
    clockCharge 1 c (blockMask c a v) x=
      if a=x then clockCharge 1 c v x else 0 := by
  by_cases ax : a=x
  · subst a
    simp only [if_true,clockCharge,row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ci : c i=x <;> simp [clockPart,blockMask,ci]
  · rw [if_neg ax]
    simp only [clockCharge,row_apply,dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases ci : c i=x <;> simp [clockPart,blockMask,ci,Ne.symm ax]

private theorem signed_clock_mask_invariant (c : Fin s→K) :
    MaskInvariant c (zeroSignedClockSpace c) := by
  intro a v hv
  apply mem_zeroSignedClockSpace.mpr
  intro x
  rw [masked_mass,mem_zeroSignedClockSpace.mp hv x,ite_self]

private theorem signed_clock_mass_zero (c : Fin s→K) (v : Fin s→K)
    (hv : v∈zeroSignedClockSpace c) : (∑ i,v i)=0 := by
  have first : clockMoment (1 : Fin s→K) c v 0=∑ i,v i := by
    simp [clockMoment,row_apply,dotProduct]
  rw [←first,allPoolMoment_grouped]
  exact Finset.sum_eq_zero (fun x _=>by rw [mem_zeroSignedClockSpace.mp hv x,zero_mul])

private theorem full_block_match_iff_mass_zero (c v : Fin s→K) (a : K) :
    blockMatch c v (zeroSignedClockSpace c) a s ↔ clockCharge 1 c v a=0 := by
  constructor
  · rintro ⟨w,hw,read⟩
    have e : clockPart c a v=clockPart c a w := by
      ext i
      by_cases same : c i=a <;> simp [clockPart,same,read i i.isLt]
    change row (1 : Fin s→K) (clockPart c a v)=0
    rw [e]
    exact mem_zeroSignedClockSpace.mp hw a
  · intro zero
    refine ⟨blockMask c a v,mem_zeroSignedClockSpace.mpr ?_,fun i _ atA=>by simp [blockMask,atA]⟩
    intro x
    rw [masked_mass]
    split_ifs with ax
    · rwa [←ax]
    · rfl

/-- This finite set counts actual nonzero reflected clocks whose
*signed* ordinary output mass is nonzero, after cancellation. -/
def effectiveReflectedScores (c v : Fin s→K) : Finset K :=
  (allPoolSites 1 c v).erase 0

theorem mem_effectiveReflectedScores {c v : Fin s→K} {a : K} :
    a∈effectiveReflectedScores c v ↔ a≠0 ∧ clockCharge 1 c v a≠0 := by
  constructor
  · intro h
    exact ⟨(Finset.mem_erase.mp h).1,(Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2⟩
  · rintro ⟨a0,mass⟩
    obtain ⟨i,ci,_⟩ := clockPool_live_witness mass
    exact Finset.mem_erase.mpr ⟨a0,Finset.mem_filter.mpr ⟨
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,ci⟩,mass⟩⟩

theorem actual_reflected_signed_scores {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasOrder p A b) :
    p/2≤(effectiveReflectedScores (reflectedClock A) b).card := by
  let c := reflectedClock A
  have h := reverse_failed_clock_blocks (r:=p/2) ho (zeroSignedClockSpace c)
    (signed_clock_mask_invariant c) (signed_clock_mass_zero c) (by omega)
  have eq : failedNodes c b (zeroSignedClockSpace c) s=effectiveReflectedScores c b := by
    ext a
    rw [mem_failedNodes,full_block_match_iff_mass_zero,mem_effectiveReflectedScores]
  rwa [eq] at h

/-- A true living unit-clock slot is distinct from all effective
nonzero reflected-score representatives. No positivity of weights
and no uniqueness among their numerical labels are assumed. -/
theorem actual_signed_living_floor_with_unit {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasOrder p A b) {t : Fin s} (live : b t≠0) (unit : nodes A t=1) :
    p/2+1≤(Finset.univ.filter (fun i : Fin s=>b i≠0)).card := by
  let c := reflectedClock A
  let L := Finset.univ.filter (fun i : Fin s=>b i≠0 ∧ c i≠0)
  let N := Finset.univ.filter (fun i : Fin s=>b i≠0)
  have covered : effectiveReflectedScores c b⊆L.image c := by
    intro a hin
    obtain ⟨nz,mass⟩ := mem_effectiveReflectedScores.mp hin
    obtain ⟨i,ci,active⟩ := clockPool_live_witness mass
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(mul_ne_zero_iff.mp active).2,ci ▸ nz⟩,ci⟩
  have count : p/2≤L.card := (actual_reflected_signed_scores ho).trans
    ((Finset.card_le_card covered).trans Finset.card_image_le)
  have nt : t∉L := by
    have t0 : c t=0 := by simp [c,reflectedClock,unit]
    simp [L,t0]
  have inc : insert t L⊆N := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|old
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp old).2.1⟩
  exact (Nat.succ_le_succ count).trans (by
    simpa only [Finset.card_insert_of_notMem nt] using Finset.card_le_card inc)

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Every genuine sharp paid compression retaining all living slots
has at least seven original positions. Its last six cannot start at
the physical origin. -/
theorem actual_sharp_seven_living_retained
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (T : Finset (Fin 18)) (kept : ∀ i,b i≠0 → i∈T) : 7≤T.card := by
  have prot := actual_sharp_protected_successors_native ha ho f6
  have score := actual_signed_living_floor_with_unit ho prot.lastLive prot.lastUnit
  have sub : (Finset.univ.filter (fun i : Fin 18=>b i≠0))⊆T :=
    fun i hi=>kept i (Finset.mem_filter.mp hi).2
  exact score.trans (Finset.card_le_card sub)

#print axioms actual_reflected_signed_scores
#print axioms actual_signed_living_floor_with_unit
#print axioms actual_sharp_seven_living_retained

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
