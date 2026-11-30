module
public import ERK12WidthEighteenAllRawOrigin
public import ERKNativeWeightedMaskRank
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

private theorem row_weighted_monomial_moment (y h v : Fin s→K) (n : ℕ) (a : K) :
    row v (weightedEval y h (monomial n a))=a*clockMoment h y v n := by
  simp only [clockMoment,row_apply,dotProduct,weightedEval_apply,eval_monomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Separate real-life clock pools are equivalent to the full
untruncated polynomial read bank; no general reverse order. -/
theorem clockPools_zero_iff_annih_full_weighted {y h v : Fin s→K} :
    (∀ a,clockCharge h y v a=0) ↔ v∈annih (weightedEval y h).range := by
  constructor
  · intro all
    have marks (n : ℕ) : clockMoment h y v n=0 := by
      rw [allPoolMoment_grouped]
      exact Finset.sum_eq_zero (fun x _=>by rw [all x,zero_mul])
    apply mem_annih.mpr
    rintro _ ⟨P,rfl⟩
    induction P using Polynomial.induction_on' with
    | add F G hf hg => rw [map_add,map_add,hf,hg,zero_add]
    | monomial n a =>
      rw [row_weighted_monomial_moment,marks,mul_zero]
  · intro paid
    apply clock_pools_zero_of_moments h y v s
    · have subset : allPoolSites h y v⊆(Finset.univ : Finset (Fin s)).image y :=
        allPoolSites_subset_slots (fun i outside=>False.elim (outside (Finset.mem_univ i)))
      have small : ((Finset.univ : Finset (Fin s)).image y).card≤s := by
        exact Finset.card_image_le.trans_eq (by simp)
      exact (Finset.card_le_card subset).trans small
    · intro n _
      have z := mem_annih.mp paid _ (show weightedEval y h (monomial n (1:K)) ∈
        (weightedEval y h).range from ⟨monomial n 1,rfl⟩)
      rw [row_weighted_monomial_moment,one_mul] at z
      exact z

private theorem raw_mask_full_read (b y h : Fin s→K) (P : K[X]) {v : Fin s→K}
    (raw : v∈ghostSpace b) :
    row v (weightedEval y (ghostRestrictRow b h) P)=row v (weightedEval y h P) := by
  simp only [row_apply,dotProduct,weightedEval_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases zero : b i=0
  · simp only [ghostRestrictRow,ite_eq_left zero]
  · rw [(mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left zero,zero_mul,zero_mul]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- With the original origin living, all raw coordinates already
satisfy the anchor. Each active original raw h-clock charges
exactly one independent full pool constraint. -/
theorem actual_all_raw_exact_core_rank_of_active_raw_clocks
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    finrank K (sharpRawAnchoredBalanced A b)+(sharpRawHClockSites A b).card=10 := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let hm := ghostRestrictRow b h
  let W := (weightedEval y hm).range
  have rawW : W≤ghostSpace b := by
    rintro _ ⟨P,rfl⟩
    apply mem_ghostSpace.mpr
    intro i
    by_cases zero : b i=0
    · simp [zero]
    · simp [weightedEval_apply,hm,ghostRestrictRow,zero]
  have same : sharpRawAnchoredBalanced A b=ghostSpace b ⊓ annih W := by
    ext v
    rw [mem_sharpRawAnchoredBalanced,Submodule.mem_inf]
    constructor
    · rintro ⟨⟨raw,_⟩,pool⟩
      refine ⟨raw,mem_annih.mpr ?_⟩
      rintro _ ⟨P,rfl⟩
      rw [raw_mask_full_read b y h P raw]
      exact mem_annih.mp (clockPools_zero_iff_annih_full_weighted.mp pool) _ ⟨P,rfl⟩
    · rintro ⟨raw,known⟩
      have origin : v 0=0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw 0)).resolve_left
        (actual_sharp_all_raw_origin_living strict ho f6 allRaw)
      refine ⟨⟨raw,origin⟩,clockPools_zero_iff_annih_full_weighted.mpr ?_⟩
      apply mem_annih.mpr
      rintro _ ⟨P,rfl⟩
      rw [←raw_mask_full_read b y h P raw]
      exact mem_annih.mp known _ ⟨P,rfl⟩
  have count : finrank K W=(weightedSites y hm).card := by
    change finrank K (weightedEval y hm).range=(weightedSites y hm).card
    rw [←weightedBand_eq_range y hm (weightedSites y hm).card le_rfl]
    exact weightedBand_rank _ _ _ le_rfl
  have equal : (sharpRawHClockSites A b).card=(weightedSites y hm).card :=
    congrArg Finset.card (actual_raw_h_sites_eq_masked (A:=A) (b:=b)).symm
  have ten : (physicalZeroSites b).card=10 := (actual_sharp_all_raw_census strict ho f6 allRaw).1
  have dims := finrank_ghost_restricted_annihilator rawW
  rw [←same,count,finrank_ghostSpace_eq_card,ten] at dims
  simpa only [equal] using dims

theorem actual_all_raw_exact_head_active_raw_label_count
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) {r : ℕ}
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5) :
    (sharpRawHClockSites A b).card=r+5 := by
  have count := actual_all_raw_exact_core_rank_of_active_raw_clocks strict ho f6 allRaw
  omega

#print axioms clockPools_zero_iff_annih_full_weighted
#print axioms actual_all_raw_exact_core_rank_of_active_raw_clocks
#print axioms actual_all_raw_exact_head_active_raw_label_count

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
