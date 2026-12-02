module

public import RKIndependentClockBlockDebits
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Two anchored raw blocks exhaust the separate clock budget -/
namespace RKResearch.Certified.Graded

open Module
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

private theorem raw_single_mem {b : Fin s→K} {i : Fin s} (raw : b i=0) :
    (Pi.single i (1:K):Fin s→K)∈(diag b).ker := by
  rw [LinearMap.mem_ker]
  funext j
  change b j*(Pi.single i (1:K):Fin s→K) j=0
  by_cases same : j=i
  · subst j
    simp [raw]
  · simp [Pi.single_eq_of_ne same]

/-- In the anchored raw space the available quotient rank is at most
two, because the original raw origin is an additional direction.
Therefore two independent clock charges make every other raw axis
whose clock differs from both charged clocks a member of the core.
This includes a clock equal to the original origin or a third clock. -/
theorem other_anchored_raw_axis_mem_of_two_blocks
    (b c : Fin s→K) (U : Submodule K (Fin s→K)) (o : Fin s)
    (rawOrigin : b o=0) (anchor : ∀ v∈U,v o=0)
    (rawCore : U≤(diag b).ker) (stable : U.map (diag c)≤U)
    (budget : finrank K (diag b).ker≤finrank K U+3)
    (P : Finset K) (two : P.card=2) (originFresh : c o∉P)
    (v : P→Fin s→K) (raw : ∀ a,v a∈(diag b).ker)
    (loud : ∀ a,v a∉U)
    (off : ∀ (a : P) (j : Fin s),c j≠(a:K) → v a j=0)
    {i : Fin s} (io : i≠o) (queryFresh : c i∉P) (bi : b i=0) :
    (Pi.single i (1:K):Fin s→K)∈U := by
  let E : (Fin s→K) →ₗ[K] K := LinearMap.proj o
  let G := (diag b).ker
  let V := G⊓E.ker
  have into : U≤V := by
    intro z hz
    exact Submodule.mem_inf.mpr ⟨rawCore hz,LinearMap.mem_ker.mpr (anchor z hz)⟩
  have drop : V<G := by
    apply lt_of_le_of_ne inf_le_left
    intro same
    have r : (Pi.single o (1:K):Fin s→K)∈G := raw_single_mem rawOrigin
    have rV : (Pi.single o (1:K):Fin s→K)∈V := by
      change (Pi.single o (1:K):Fin s→K)∈G⊓E.ker
      rw [same]
      exact r
    have k := (Submodule.mem_inf.mp rV).2
    have e := LinearMap.mem_ker.mp k
    change (Pi.single o (1:K):Fin s→K) o=0 at e
    exact one_ne_zero (by simpa only [Pi.single_eq_same] using e)
  have rank := Submodule.finrank_lt_finrank_of_lt drop
  change finrank K G≤finrank K U+3 at budget
  by_contra missing
  let Q := insert (c i) P
  have old (a : Q) (ne : (a:K)≠c i) : (a:K)∈P :=
    (Finset.mem_insert.mp a.property).resolve_left ne
  let w (a : Q) : Fin s→K := if h : (a:K)=c i
    then Pi.single i (1:K) else v ⟨a,old a h⟩
  have wV (a : Q) : w a∈V := by
    by_cases same : (a:K)=c i
    · simp only [w,dite_eq_left same]
      exact Submodule.mem_inf.mpr ⟨raw_single_mem bi,LinearMap.mem_ker.mpr
        (by change (Pi.single i (1:K):Fin s→K) o=0; exact Pi.single_eq_of_ne io.symm _)⟩
    · simp only [w,dite_eq_right same]
      exact Submodule.mem_inf.mpr ⟨raw _,LinearMap.mem_ker.mpr (off _ o (fun equal=>originFresh (equal.symm ▸ (old a same))))⟩
  have wU (a : Q) : w a∉U := by
    by_cases same : (a:K)=c i
    · simp only [w,dite_eq_left same]
      exact missing
    · simp only [w,dite_eq_right same]
      exact loud _
  have alloff (a : Q) (j : Fin s) (joff : c j≠(a:K)) : w a j=0 := by
    by_cases same : (a:K)=c i
    · simp only [w,dite_eq_left same]
      apply Pi.single_eq_of_ne
      intro ji
      subst j
      exact joff same.symm
    · simp only [w,dite_eq_right same]
      exact off _ j joff
  have debit := card_clock_block_debits_add_core_le into stable Q w wV wU alloff
  change (insert (c i) P).card+finrank K U≤finrank K V at debit
  rw [Finset.card_insert_of_notMem queryFresh,two] at debit
  omega

#print axioms other_anchored_raw_axis_mem_of_two_blocks

end
end RKResearch.Certified.Graded
end
