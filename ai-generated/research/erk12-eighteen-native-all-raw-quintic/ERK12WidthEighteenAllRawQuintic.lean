module
public import ERK12WidthEighteenSpillSpread
public import ERKNativeInvariantSubspread
public import ERK12WidthEighteenLiteralSuffixKernel
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev sharpRawSextic (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    Submodule K (Fin 18→K) := zeroSpace A 6 ⊓ ghostSpace b

/-- Raw anchored vectors whose full local h pools separately vanish. -/
def sharpRawAnchoredBalanced (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    Submodule K (Fin 18→K) :=
  zeroAt (ghostSpace b) 0 ⊓
    ⨅ z : K,(clockPoolForm (quadraticSeed A b) (reflectedClock A) z).ker

theorem mem_sharpRawAnchoredBalanced {v : Fin 18→K} :
    v∈sharpRawAnchoredBalanced A b ↔ (v∈ghostSpace b ∧ v 0=0) ∧
      ∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) v z=0 := by
  simp only [sharpRawAnchoredBalanced,Submodule.mem_inf,mem_zeroAt,Submodule.mem_iInf,
    LinearMap.mem_ker,clockPoolForm_apply]

theorem diag_mem_ghostSpace (c : Fin 18→K) {v : Fin 18→K} (raw : v∈ghostSpace b) :
    diag c v∈ghostSpace b := by
  apply mem_ghostSpace.mpr
  intro i
  rw [diag_apply,mul_left_comm,mem_ghostSpace.mp raw i,mul_zero]

theorem sharp_raw_anchored_balanced_clock_invariant :
    (sharpRawAnchoredBalanced A b).map (diag (nodes A))≤sharpRawAnchoredBalanced A b := by
  rintro _ ⟨v,orig,rfl⟩
  obtain ⟨⟨raw,origin⟩,pools⟩ := mem_sharpRawAnchoredBalanced.mp orig
  have ref : diag (reflectedClock A) v∈sharpRawAnchoredBalanced A b := by
    apply mem_sharpRawAnchoredBalanced.mpr
    refine ⟨⟨diag_mem_ghostSpace _ raw,by rw [diag_apply,origin,mul_zero]⟩,fun z=>?_⟩
    rw [clockCharge_diag,pools z,mul_zero]
  have eq : diag (nodes A) v=v-diag (reflectedClock A) v := by
    ext i
    simp [reflectedClock,diag_apply,sub_mul]
  rw [eq]
  exact (sharpRawAnchoredBalanced A b).sub_mem orig ref

variable [CharZero K]

theorem actual_sharp_raw_balanced_le_sextic
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    sharpRawAnchoredBalanced A b≤sharpRawSextic A b := by
  intro v hv
  obtain ⟨⟨raw,origin⟩,pool⟩ := mem_sharpRawAnchoredBalanced.mp hv
  refine Submodule.mem_inf.mpr ⟨?_,raw⟩
  apply (actual_sharp_anchored_H6_iff_h_marks strict ho f6 raw).mpr
  refine ⟨origin,fun k=>?_⟩
  rw [sharp_h_mark_eq_clockMoment,allPoolMoment_grouped]
  exact Finset.sum_eq_zero fun z _=>by rw [pool z,zero_mul]

/-- In the all-raw quintic branch the exact sextic raw bank is
the genuine one-step spread, not the whole original sextic bank. -/
theorem actual_sharp_all_raw_sextic_eq_spread
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    sharpRawSextic A b=sharpForwardClockSpread A := by
  have g : sharpForwardClockSpread A≤ghostSpace b := by
    apply sup_le allRaw
    rintro _ ⟨v,hv,rfl⟩
    exact diag_mem_ghostSpace _ (allRaw hv)
  have inc : sharpForwardClockSpread A≤sharpRawSextic A b :=
    le_inf (sharpForwardClockSpread_le A) g
  have rank := (actual_sharp_spill_spread_frame strict ho f6).1
  have proper : sharpRawSextic A b<zeroSpace A 6 := lt_of_le_of_ne inf_le_left (fun all=>by
    apply (actual_width18_sharp_requires_spill_and_live_peers strict ho f6).1
    intro v hv
    have raw := (Submodule.mem_inf.mp (show v∈sharpRawSextic A b from all.symm ▸ hv)).2
    change diag b v=0 at raw
    refine ⟨0,(zeroSpace A 5).zero_mem,0,(zeroSpace A 5).zero_mem,?_⟩
    simpa only [map_zero,add_zero] using raw)
  have le6 := Submodule.finrank_lt_finrank_of_lt proper
  change finrank K (sharpRawSextic A b)<WidthPureRank A 6 at le6
  exact (Submodule.eq_of_le_of_finrank_le inc (by omega)).symm

/-- Raw h-pool-balanced anchored columns already belong to original
grade five in the all-raw quintic branch, by invariant subspread
rather than any fitting of head values on the raw labels. -/
theorem actual_sharp_all_raw_balanced_is_quintic
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    sharpRawAnchoredBalanced A b≤zeroSpace A 5 := by
  obtain ⟨rank,_,escape⟩ := actual_sharp_spill_spread_frame strict ho f6
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have one : finrank K (sharpForwardClockSpread A)≤finrank K (zeroSpace A 5)+1 := by
    change _≤WidthPureRank A 5+1
    omega
  have inside := actual_sharp_raw_balanced_le_sextic strict ho f6
  rw [actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw] at inside
  exact invariant_bank_inside_lower_of_unit_spread one escape inside
    sharp_raw_anchored_balanced_clock_invariant

def sharpRawHClockSites (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Finset K := by
  classical
  exact (Finset.univ.filter (fun i=>b i=0 ∧ quadraticSeed A b i≠0)).image (reflectedClock A)

/-- Actual all-raw quintic forces at least five distinct raw h-active
original clocks. With at most four the complete actual H6 would be
invariant by separate pool detection, which cannot occur. -/
theorem actual_sharp_all_raw_five_h_clock_sites
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    5≤(sharpRawHClockSites A b).card := by
  classical
  by_contra small
  have cap : (sharpRawHClockSites A b).card≤4 := by omega
  have cover : sharpRawSextic A b≤sharpRawAnchoredBalanced A b := by
    intro v hv
    obtain ⟨pure,raw⟩ := Submodule.mem_inf.mp hv
    obtain ⟨origin,marks⟩ := (actual_sharp_anchored_H6_iff_h_marks strict ho f6 raw).mp pure
    apply mem_sharpRawAnchoredBalanced.mpr
    refine ⟨⟨raw,origin⟩,clock_pools_zero_of_moments _ _ _ 4 ?_ ?_⟩
    · have covered : allPoolSites (quadraticSeed A b) (reflectedClock A) v ⊆
          sharpRawHClockSites A b := by
        intro z hz
        obtain ⟨i,clock,active⟩ := clockPool_live_witness (Finset.mem_filter.mp hz).2
        have zero : b i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_right
          (mul_ne_zero_iff.mp active).2
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,zero,(mul_ne_zero_iff.mp active).1⟩,clock⟩
      exact (Finset.card_le_card covered).trans cap
    · intro k kp
      rw [←sharp_h_mark_eq_clockMoment]
      exact marks ⟨k,kp⟩
  have equal := le_antisymm cover (actual_sharp_raw_balanced_le_sextic strict ho f6)
  have stable := sharp_raw_anchored_balanced_clock_invariant (A:=A) (b:=b)
  rw [←equal,actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw] at stable
  exact (actual_sharp_spill_spread_frame strict ho f6).2.2 stable

#print axioms actual_sharp_all_raw_sextic_eq_spread
#print axioms actual_sharp_all_raw_balanced_is_quintic
#print axioms actual_sharp_all_raw_five_h_clock_sites

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
