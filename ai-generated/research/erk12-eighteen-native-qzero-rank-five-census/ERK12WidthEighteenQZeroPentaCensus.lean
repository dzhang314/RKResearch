module
public import ERK12WidthEighteenPrefixLocalTwoSlots
public import ERK12WidthEighteenQZeroConstantMatching
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section

/-- Saturation of a finite selected label count, with no implicit
geometric independence assumption. -/
theorem finite_clock_slice_all_saturate {ι K : Type*} [DecidableEq K]
    (T : Finset ι) (c : ι → K) (M : Finset K)
    (labels : T.image c⊆M)
    (cap : ∀ a∈M,(T.filter (fun i=>c i=a)).card≤2)
    (full : T.card=2*M.card) :
    ∀ a∈M,(T.filter (fun i=>c i=a)).card=2 := by
  let g : K → ℕ := fun a=>(T.filter (fun i=>c i=a)).card
  have s : (∑ x∈M,g x)=T.card := by
    rw [Finset.card_eq_sum_card_image c T]
    symm
    apply Finset.sum_subset labels
    intro x _ away
    have z : T.filter (fun i=>c i=x)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨iT,loc⟩ := Finset.mem_filter.mp hi
      exact away (Finset.mem_image.mpr ⟨i,iT,loc⟩)
    simp [g,z]
  intro a ha
  by_contra off
  have strict : g a<2 := lt_of_le_of_ne (cap a ha) off
  have r := Finset.sum_lt_sum (fun x hx=>cap x hx) ⟨a,ha,strict⟩
  change (∑ x∈M,g x)<∑ _x∈M,(2:ℕ) at r
  have bound : (∑ x∈M,g x)<2*M.card := by simpa [Nat.mul_comm] using r
  rw [s,full] at bound
  exact (lt_irrefl _) bound

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Original high-head Q=0 kernel census: the measured prefix is
literally length 12 and every one of its six fixed labels has
exactly two physical rows. This is not yet an exclusion. -/
theorem actual_qzero_penta_prefix_exact_two_each
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i∈Ret.kept)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 6)
    (rank : finrank K (sharpRawAnchoredBalanced A b)+5=5)
    {g : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (five : M.card=5) (model : ∀ a : K,a∈M ↔ originalLobattoClockD a=0) :
    sharpRawAnchoredBalanced A b=⊥ ∧ cut.val=12 ∧
      (∀ i : Fin 18,i < cut → nodes A i∈insert (0:K) M) ∧
      ∀ a∈insert (0:K) M,(sharpOriginalClockSlice A cut a).card=2 := by
  have G : sharpRawAnchoredBalanced A b=⊥ :=
    Submodule.finrank_eq_zero.mp (show finrank K (sharpRawAnchoredBalanced A b)=0 by omega)
  have gz : g=0 := by
    rw [G,Submodule.mem_bot] at core
    exact core
  have bound := sharp_original_prefix_noncore_budget Ret C keepEarly rank
  have old := sharp_omissions_add_original_prefix Ret C keepEarly
  have nc : cut.val=12 := by omega
  have on (i : Fin 18) (early : i < cut) : nodes A i∈insert (0:K) M := by
    have e := congrFun Qzero i
    simp only [sharp_normalizedTerminal_early_zero (b:=b) early,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,late i early,gz,Pi.zero_apply,mul_zero,add_zero] at e
    rw [unitSixModel_at] at e
    change nodes A i*originalLobattoClockD (nodes A i)=0 at e
    rcases mul_eq_zero.mp e with hz|hr
    · exact Finset.mem_insert.mpr (Or.inl hz)
    · exact Finset.mem_insert_of_mem ((model _).mpr hr)
  have inc : (Finset.Iio cut).image (nodes A) ⊆ insert (0:K) M := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact on i (Finset.mem_Iio.mp hi)
  have noZero : (0:K)∉M := by
    intro hz
    have h := (model 0).mp hz
    norm_num [originalLobattoClockD] at h
  have total : (Finset.Iio cut).card=2*(insert (0:K) M).card := by
    rw [Fin.card_Iio,nc,Finset.card_insert_of_notMem noZero,five]
  refine ⟨G,nc,on,?_⟩
  exact finite_clock_slice_all_saturate (Finset.Iio cut) (nodes A) (insert (0:K) M) inc
    (fun a _=>actual_all_raw_core_zero_prefix_two_slots strict ho f6 allRaw cut late line head G a) total

#print axioms actual_qzero_penta_prefix_exact_two_each

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
