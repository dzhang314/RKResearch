module
public import ERKNativeBlockMatchClockStep
public import ERKNativeOneDropTwoToOne
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace RKCert.Endpoint

open RKResearch.Certified.Graded
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

def stillMatchableLabels (M : Finset K) (c v : Fin s → K)
    (U : Submodule K (Fin s → K)) (n : ℕ) : Finset K :=
  M.filter (fun a=>blockMatch c v U a n)

private theorem one_clock_drop (M : Finset K) (c v : Fin s → K)
    (U : Submodule K (Fin s → K)) (i : Fin s) :
    (stillMatchableLabels M c v U i.val).card ≤ (stillMatchableLabels M c v U (i.val+1)).card+1 := by
  let nextSet := stillMatchableLabels M c v U (i.val+1)
  have sub : stillMatchableLabels M c v U i.val ⊆ insert (c i) nextSet := by
    intro a ma
    obtain ⟨ma,old⟩ := Finset.mem_filter.mp ma
    by_cases q : blockMatch c v U a (i.val+1)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ma,q⟩)
    · exact Finset.mem_insert.mpr (Or.inl (clock_of_first_failed_actual_read i old q).symm)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

/-- If at least two selected numeric labels are each eventually
detected, one original step has exactly two clearable labels just
before it and exactly one immediately after it. A repeated
physical clock does not cause multiple labels to open at once. -/
theorem actual_penultimate_constant_detection (M : Finset K) (c v : Fin s → K)
    (U : Submodule K (Fin s → K)) (cut : Fin s) (card : 2≤M.card)
    (done : ∀ a∈M,¬blockMatch c v U a cut.val) :
    ∃ i : Fin s,i < cut ∧ ∃ a g : K,a≠g ∧ a∈M ∧ g∈M ∧
      blockMatch c v U a i.val ∧ blockMatch c v U g i.val ∧
      blockMatch c v U g (i.val+1) ∧ ∀ x∈M,x≠g → ¬blockMatch c v U x (i.val+1) := by
  let S := stillMatchableLabels M c v U
  have initial : 2≤(S 0).card := by
    have e : S 0=M := Finset.filter_true_of_mem (fun a _=>blockMatch_at_empty_prefix c v U a)
    rwa [e]
  have step (j : ℕ) (hj : j < cut.val) : (S j).card≤(S (j+1)).card+1 :=
    one_clock_drop M c v U ⟨j,hj.trans cut.isLt⟩
  have stop : (S cut.val).card≤1 := by
    have e : S cut.val=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun a h=>by
      obtain ⟨ma,hit⟩ := Finset.mem_filter.mp h
      exact done a ma hit)
    simp [e]
  obtain ⟨j,earlier,two,one⟩ :=
    nat_one_drop_crosses_two_to_one (fun n=>(S n).card) cut.val step initial stop
  let i : Fin s := ⟨j,earlier.trans cut.isLt⟩
  have oneG : (S (j+1)).card=1 := one
  obtain ⟨g,sole⟩ := Finset.card_eq_one.mp oneG
  have gH : g∈S (j+1) := by simp [sole]
  obtain ⟨hg,gFree⟩ := Finset.mem_filter.mp gH
  have priorG : blockMatch c v U g j := blockMatch_of_earlier_prefix (Nat.le_succ _) gFree
  have mg : g∈S j := Finset.mem_filter.mpr ⟨hg,priorG⟩
  have rem : ((S j).erase g).card=1 := by rw [Finset.card_erase_of_mem mg,two]
  obtain ⟨a,aG⟩ := Finset.card_eq_one.mp rem
  have h : a∈(S j).erase g := by simp [aG]
  obtain ⟨ne,ha⟩ := Finset.mem_erase.mp h
  obtain ⟨aM,aFree⟩ := Finset.mem_filter.mp ha
  refine ⟨i,earlier,a,g,ne,aM,hg,aFree,priorG,gFree,fun x mx neF free=>?_⟩
  have got : x∈S (j+1) := Finset.mem_filter.mpr ⟨mx,free⟩
  rw [sole,Finset.mem_singleton] at got
  exact neF got

#print axioms actual_penultimate_constant_detection

end
end RKCert.Endpoint
end
