module
public import ERK12NativeCardinalPairBezout
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Polynomial
open scoped Classical
noncomputable section

def realLobattoPoly : ℝ[X] :=
  monomial 5 132-monomial 4 330+monomial 3 300-monomial 2 120+monomial 1 20-1

theorem real_lobatto_eval (t : ℝ) : realLobattoPoly.eval t=originalLobattoClockD t := by
  simp [realLobattoPoly,originalLobattoClockD]

private theorem real_lobatto_degree : realLobattoPoly.natDegree≤5 := by
  have sub (p q : ℝ[X]) (hp : p.natDegree≤5) (hq : q.natDegree≤5) :
      (p-q).natDegree≤5 := (natDegree_sub_le p q).trans (max_le hp hq)
  unfold realLobattoPoly
  repeat' first | apply natDegree_add_le_of_degree_le | apply sub
  all_goals first
    | (apply (natDegree_monomial_le _).trans; decide)
    | simp

private theorem real_lobatto_nonzero : realLobattoPoly≠0 := by
  intro zero
  have e := real_lobatto_eval (1:ℝ)
  rw [zero,eval_zero] at e
  norm_num [originalLobattoClockD] at e

private theorem real_sign_at_fifths (i : Fin 5) :
    originalLobattoClockD ((i.val:ℝ)/5)*
      originalLobattoClockD (((i.val+1:ℕ):ℝ)/5)<0 := by
  fin_cases i <;> norm_num [originalLobattoClockD]

private theorem real_root_in_window (i : Fin 5) :
    ∃ z : ℝ,(i.val:ℝ)/5<z ∧ z<(((i.val+1:ℕ):ℝ)/5) ∧ originalLobattoClockD z=0 := by
  let a := (i.val:ℝ)/5
  let b := ((i.val+1:ℕ):ℝ)/5
  have ab : a≤b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) (by norm_num)
  have cont : Continuous (originalLobattoClockD : ℝ → ℝ) := by
    change Continuous (fun x : ℝ=>132*x^5-330*x^4+300*x^3-120*x^2+20*x-1)
    have c5 : Continuous (fun x : ℝ=>132*x^5) := continuous_const.mul (continuous_id.pow 5)
    have c4 : Continuous (fun x : ℝ=>330*x^4) := continuous_const.mul (continuous_id.pow 4)
    have c3 : Continuous (fun x : ℝ=>300*x^3) := continuous_const.mul (continuous_id.pow 3)
    have c2 : Continuous (fun x : ℝ=>120*x^2) := continuous_const.mul (continuous_id.pow 2)
    have c1 : Continuous (fun x : ℝ=>20*x) := continuous_const.mul continuous_id
    exact (((((c5.sub c4).add c3).sub c2).add c1).sub continuous_const)
  rcases mul_neg_iff.mp (real_sign_at_fifths i) with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨z,inside,zero⟩ := intermediate_value_Ioo' ab cont.continuousOn ⟨r,l⟩
    exact ⟨z,inside.1,inside.2,zero⟩
  · obtain ⟨z,inside,zero⟩ := intermediate_value_Ioo ab cont.continuousOn ⟨l,r⟩
    exact ⟨z,inside.1,inside.2,zero⟩

/-- The real fixed quintic has exactly five distinct true real
roots, in the open consecutive fifth intervals. The upper count
uses only the actual degree bound, not a rational fitting rule. -/
theorem actual_real_lobatto_five_grid :
    ∃ z : Fin 5 → ℝ,StrictMono z ∧
      (∀ i,0<z i ∧ z i<1 ∧ originalLobattoClockD (z i)=0) ∧
      ∀ w : ℝ,originalLobattoClockD w=0 ↔ ∃ i,z i=w := by
  choose z lo hi root using real_root_in_window
  have mono : StrictMono z := by
    intro i j lt
    have n : i.val+1≤j.val := Nat.succ_le_of_lt lt
    have bound : (((i.val+1:ℕ):ℝ)/5)≤(j.val:ℝ)/5 :=
      div_le_div_of_nonneg_right (by exact_mod_cast n) (by norm_num)
    exact (hi i).trans (bound.trans_lt (lo j))
  refine ⟨z,mono,fun i=>?_ ,fun w=>?_⟩
  · have l : (0:ℝ)≤(i.val:ℝ)/5 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have h : (((i.val+1:ℕ):ℝ)/5)≤1 := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<5)).mpr
      simpa using (show ((i.val+1:ℕ):ℝ)≤5 by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact ⟨l.trans_lt (lo i),(hi i).trans_le h,root i⟩
  · constructor
    · intro rwz
      by_contra absent
      let M := Finset.univ.image z
      have card : M.card=5 := by
        change (Finset.univ.image z).card=5
        rw [Finset.card_image_of_injective _ mono.injective,Finset.card_univ,Fintype.card_fin]
      have fresh : w∉M := fun native=>by
        obtain ⟨i,_,eq⟩ := Finset.mem_image.mp native
        exact absent ⟨i,eq⟩
      have sub : insert w M ⊆ realLobattoPoly.roots.toFinset := by
        intro u mem
        apply Multiset.mem_toFinset.mpr
        apply (mem_roots real_lobatto_nonzero).mpr
        change realLobattoPoly.eval u=0
        rw [real_lobatto_eval]
        rcases Finset.mem_insert.mp mem with e|e
        · rwa [e]
        · obtain ⟨i,_,e⟩ := Finset.mem_image.mp e
          rw [←e]; exact root i
      have n := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem fresh,card] at n
      have cap : realLobattoPoly.roots.toFinset.card≤5 :=
        ((Multiset.toFinset_card_le realLobattoPoly.roots).trans (card_roots' realLobattoPoly)).trans real_lobatto_degree
      exact (by omega : False)
    · rintro ⟨i,rfl⟩
      exact root i

#print axioms actual_real_lobatto_five_grid

end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
