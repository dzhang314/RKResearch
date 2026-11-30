module
public import ERK12WidthEighteenQZeroConstantMatching
public import RKCert.ReviewedNative.ClockStableFiberSupport

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Every actually measured nonzero foreign label consumes an
independent true local core rank in the Q=0 original chart.
No head-visibility hypothesis is needed. At head length four
this is stronger than the generic ten-raw-slot bound. -/
theorem actual_qzero_distinct_nonzero_foreign_le_core_rank
    {cut : Fin 18} {g η : Fin 18 → K} {α : K}
    (core : g∈sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (F : Finset K)
    (foreign : ∀ a∈F,a≠0 ∧ originalLobattoClockD a≠0 ∧
      ∃ i : Fin 18,i < cut ∧ nodes A i=a) :
    F.card≤finrank K (sharpRawAnchoredBalanced A b) := by
  let c := nodes A
  let G := sharpRawAnchoredBalanced A b
  let S : Finset (ClockSite c) := Finset.univ.filter (fun x=>(x:K)∈F)
  have image : S.image (fun x : ClockSite c=>(x:K))=F := by
    ext a
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hx).2
    · intro h
      obtain ⟨_,_,i,_,label⟩ := foreign a h
      have m : ((clockLabel c i : ClockSite c):K)∈F := by
        change nodes A i∈F
        rw [label]
        exact h
      exact Finset.mem_image.mpr ⟨clockLabel c i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩,label⟩
  have count : S.card=F.card := by
    rw [←image,Finset.card_image_of_injective _ Subtype.val_injective]
  let d : ClockSite c → ℕ := fun x=>finrank K (clockFiberColumns c G x)
  have mark (x : ClockSite c) (xs : x∈S) : 1≤d x := by
    have seen : (x:K)∈F := (Finset.mem_filter.mp xs).2
    obtain ⟨a0,d0,i,early,ix⟩ := foreign (x:K) seen
    have t := congrFun Qzero i
    have noT := sharp_normalizedTerminal_early_zero (b:=b) early
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,late i early,noT,mul_zero,zero_add,add_zero] at t
    rw [unitSixModel_at,ix] at t
    have n : g i≠0 := by
      rw [←t]
      exact mul_ne_zero a0 d0
    let j : ClockFiber c x := ⟨i,Subtype.ext ix⟩
    let v := clockFiberRestrict c x g
    have vis : v≠0 := by
      intro z
      have bad := congrFun z j
      change g i=0 at bad
      exact n bad
    have mem : v∈clockFiberColumns c G x := Submodule.mem_map_of_mem core
    by_contra small
    have zero : clockFiberColumns c G x=⊥ := Submodule.finrank_eq_zero.mp
      (show finrank K (clockFiberColumns c G x)=0 by change d x=0; omega)
    rw [zero,Submodule.mem_bot] at mem
    exact vis mem
  have lower : S.card≤∑ x∈S,d x := by
    simpa using (Finset.sum_le_sum (fun x xs=>mark x xs) :
      (∑ _x∈S,(1:ℕ))≤∑ x∈S,d x)
  have stable : G.map (diag c)≤G := sharp_raw_anchored_balanced_clock_invariant
  calc
    F.card = S.card := count.symm
    _ ≤ ∑ x∈S,d x := lower
    _ ≤ ∑ x : ClockSite c,d x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
    _ = finrank K G := sum_finrank_clockFiberColumns_eq_of_stable c G stable

#print axioms actual_qzero_distinct_nonzero_foreign_le_core_rank

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
