module
public import SDIRKSevenHiddenThirdEntrance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

def CubicClockStable (A : Matrix (Fin 8) (Fin 8) K) : Prop :=
  ∀ w∈zeroSpace A 3, diag (nodes A) w∈zeroSpace A 3

omit [CharZero K] in
theorem actual_two_ghost_hidden_clock_stable (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i,A i i≠0) (ghost : (ghostSet b).card=2)
    (p : zeroSpace A 3≤ghostSpace b) : CubicClockStable A := by
  have eq := Submodule.eq_of_le_of_finrank_le p (by
    rw [ghostSpace_rank b,ghost,(grade_three_rank ho ha hn).2])
  intro w hw
  rw [eq] at hw ⊢
  apply mem_ghostSpace.mpr
  intro i hi
  rw [diag_apply,mem_ghostSpace.mp hw i hi,mul_zero]

omit [CharZero K] in
/-- With clock stability, cubic defect support is literally confined to
one of the first two clocks. Neither the tested weight nor stability of
higher pure flags is required. -/
theorem actual_clock_stable_pure_off_head (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (st : CubicClockStable A) (i : Fin 8) (h0 : nodes A i≠γ) (h1 : nodes A i≠nodes A 1) :
    CubicPureAt A i := by
  let F := zeroSpace A 3
  intro a h
  let w := diag (nodes A) a-(nodes A 1) • a
  let v := diag (nodes A) w-γ • w
  have hw : w∈F := F.sub_mem (st a h) (F.smul_mem _ h)
  have hv : v∈F := F.sub_mem (st w hw) (F.smul_mem _ hw)
  have we (j : Fin 8) : w j=(nodes A j-nodes A 1)*a j := by
    change nodes A j*a j-nodes A 1*a j=_
    ring
  have ve (j : Fin 8) : v j=(nodes A j-γ)*w j := by
    change nodes A j*w j-γ*w j=_
    ring
  have vv0 : v 0=0 := by rw [ve,SDIRKSeven.clock₀ ha hd,sub_self,zero_mul]
  have vv1 : v 1=0 := by rw [ve,we,sub_self,zero_mul,mul_zero]
  have vd := congrFun (SDIRKSeven.cubic_head_unique ho ha hd hγ hv vv0 vv1) i
  change v i=0 at vd
  rw [ve,we] at vd
  exact (mul_eq_zero.mp ((mul_eq_zero.mp vd).resolve_left (sub_ne_zero.mpr h0))).resolve_left
    (sub_ne_zero.mpr h1)

/-- Front phase chronology rules out either head clock for the actual
third row, including the zero near-edge branch. -/
theorem actual_third_distinct_from_both_head_clocks (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    nodes A 2≠γ ∧ nodes A 2≠nodes A 1 := by
  let u := frontFirstGap γ A
  let w := frontThirdGap γ A
  have u0 := (actual_front_local_reads ho ha hd hγ).first_ne
  have h : frontThirdGap γ A≠0 ∧ frontThirdGap γ A≠frontFirstGap γ A := by
    rcases actual_front_phase ho ha hd hγ with l|r
    · refine ⟨?_,?_⟩
      · intro e
        rw [l.third] at e
        exact l.first_ne_two (by linear_combination -e)
      · intro e
        rw [l.third] at e
        exact l.first_ne_one (by linear_combination (-(1/2):K)*e)
    · refine ⟨?_,?_⟩
      · rw [r.third]
        exact mul_ne_zero (by norm_num) u0
      · intro e
        rw [r.third] at e
        exact u0 (by linear_combination e)
  rw [actual_front_clock₂ hγ,actual_front_clock₁ ha hd hγ]
  constructor
  · intro e
    apply h.1
    apply (mul_eq_zero.mp ?_).resolve_left hγ
    change γ*w=0
    linear_combination e
  · intro e
    apply h.2
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hγ
    change γ*(w-u)=0
    linear_combination e

theorem actual_stable_hidden_third_ingress (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (st : CubicClockStable A) : CubicPureAt A 2 ∧ FrontArithmeticPhase γ A ∧
      arithmeticKappa (frontFirstGap γ A)≠0 ∧ pureThirdPolynomial (frontFirstGap γ A)=0 := by
  obtain ⟨a,c⟩ := actual_third_distinct_from_both_head_clocks ho ha hd hγ
  have p := actual_clock_stable_pure_off_head ho ha hd hγ st 2 a c
  exact ⟨p,actual_hidden_third_arithmetic ho ha hd hγ p⟩

#print axioms actual_clock_stable_pure_off_head
#print axioms actual_stable_hidden_third_ingress
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
