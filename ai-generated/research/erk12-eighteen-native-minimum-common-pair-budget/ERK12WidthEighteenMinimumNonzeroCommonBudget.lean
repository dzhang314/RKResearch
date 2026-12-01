module
public import ERK12WidthEighteenMinimumPrefixNumeratorFlags
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair
open scoped Matrix Classical
noncomputable section

theorem minimum_numerator_distinct_root_bound {Q : ℝ[X]} (nonzero : Q≠0)
    (degree : Q.natDegree ≤ 2) (S : Finset ℝ) (vanish : ∀ x∈S,Q.eval x=0) :
    S.card ≤ 2 := by
  by_contra! tooMany
  apply nonzero
  have d : Q.degree < (S.card:WithBot ℕ) := by
    rw [degree_eq_natDegree nonzero]
    exact WithBot.coe_lt_coe.mpr (degree.trans_lt tooMany)
  exact eq_zero_of_degree_lt_of_eval_finset_eq_zero S d vanish

/-- The images used here are distinct actually repeated clock labels;
there is no unproved statement yet about common roots that have not
appeared, or about how many times one common clock occurs in the raw bank. -/
theorem minimum_nonzero_completed_clock_budget
    {c w : Fin 18→ℝ} {R : Finset (Fin 18)} {Q : ℝ[X]}
    (flags : MinimumPrefixNumeratorFlags c w R Q)
    (nz : Q≠0) (degree : Q.natDegree ≤ 2) :
    let S := (completionRows R c).image c
    (∀ x∈S,x≠0 ∧ originalLobattoClockD x=0 ∧ Q.eval x=0) ∧
    S.card ≤ 2 ∧
    ((∃ i∈R,c i=0) → S.card ≤ 1) ∧
    ((∀ x,originalLobattoClockD x=0 → Q.eval x≠0) → S=∅) := by
  dsimp only
  let S := (completionRows R c).image c
  have roots (x : ℝ) (hx : x∈S) : x≠0 ∧ originalLobattoClockD x=0 ∧ Q.eval x=0 := by
    obtain ⟨i,iC,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨iR,j,jR,ji,same⟩ := mem_completion_rows.mp iC
    exact flags.repeated i iR j jR (ne_of_gt ji) same.symm
  refine ⟨roots,minimum_numerator_distinct_root_bound nz degree S (fun x h=>(roots x h).2.2),?_,?_⟩
  · rintro ⟨i,iR,zero⟩
    have anchor := flags.atZero i iR zero
    have out : (0:ℝ)∉S := fun h=>(roots 0 h).1 rfl
    have cap := minimum_numerator_distinct_root_bound nz degree (insert 0 S) (fun x hx=>by
      rcases (Finset.mem_insert.mp hx) with rfl|inS
      · exact anchor
      · exact (roots x inS).2.2)
    rw [Finset.card_insert_of_notMem out] at cap
    change S.card ≤ 1
    omega
  · intro no
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact no x (roots x hx).2.1 (roots x hx).2.2

#print axioms minimum_nonzero_completed_clock_budget

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
