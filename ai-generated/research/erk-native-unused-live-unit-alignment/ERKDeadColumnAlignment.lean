module

public import ERKSwapParallelTerminalRows
public import ERKLastUnitSeedAbsorption
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-! # Move a physically unused unit stage to the terminal, then align -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}

/-- Preserve the relative order of all other physical stages and move
one selected stage to the literal last position. -/
def movePhysicalToLast (j : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  finSuccEquivLast.trans (finSuccEquiv' j).symm

@[simp] theorem movePhysicalToLast_last (j : Fin (n+1)) :
    movePhysicalToLast j (Fin.last n)=j := by
  simp only [movePhysicalToLast,Equiv.trans_apply,finSuccEquivLast_last,finSuccEquiv'_symm_none]

@[simp] theorem movePhysicalToLast_prefix (j : Fin (n+1)) (i : Fin n) :
    movePhysicalToLast j i.castSucc=j.succAbove i := by
  simp only [movePhysicalToLast,Equiv.trans_apply,finSuccEquivLast_castSucc,finSuccEquiv'_symm_some]

/-- Only the moved stage's entire actual column need be zero. Its
incoming row is untouched, and strictness survives the physical move. -/
theorem strict_move_unused_stage_last {A : Matrix (Fin (n+1)) (Fin (n+1)) K}
    (strict : ∀ i j, i≤j → A i j=0) (j : Fin (n+1)) (dead : ∀ i, A i j=0) :
    let e := movePhysicalToLast j
    ∀ i k, i≤k → (A.submatrix e e) i k=0 := by
  let e := movePhysicalToLast j
  change ∀ i k : Fin (n+1), i≤k → A (e i) (e k)=0
  intro i k
  refine Fin.lastCases ?_ (fun q=>?_) k
  · intro _
    rw [show e (Fin.last n)=j from movePhysicalToLast_last j]
    exact dead _
  · refine Fin.lastCases ?_ (fun r=>?_) i
    · intro bad
      exact False.elim (not_le_of_gt (Fin.castSucc_lt_last q) bad)
    · intro le
      rw [show e r.castSucc=j.succAbove r from movePhysicalToLast_prefix j r,
        show e q.castSucc=j.succAbove q from movePhysicalToLast_prefix j q]
      exact strict _ _ ((Fin.strictMono_succAbove j).monotone (by exact le))

/-- A live unit-abscissa stage whose column is wholly unused gives
a same-width alignment by an actual strict permutation and literal
terminal absorption. No residual shape assumption is imposed. -/
theorem strict_unused_live_unit_aligns {A : Matrix (Fin (n+1)) (Fin (n+1)) K}
    {b : Fin (n+1)→K} (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder p A b)
    (enough : 2≤p) (j : Fin (n+1)) (dead : ∀ i, A i j=0)
    (live : b j≠0) (unit : nodes A j=1) :
    ∃ (B : Matrix (Fin (n+1)) (Fin (n+1)) K) (w : Fin (n+1)→K),
      (∀ i j, i≤j → B i j=0) ∧ HasOrder p B w ∧ firstSeed B w=0 := by
  let e := movePhysicalToLast j
  let V := A.submatrix e e
  let w := b ∘ e
  have st : ∀ i j, i≤j → V i j=0 := strict_move_unused_stage_last strict j dead
  have ord : HasOrder p V w := by
    intro t h
    change (t.factorial : K)*row (b ∘ e) (Φ t (A.submatrix e e))=1
    rw [erk_permute_phi,erk_permute_row]
    exact ho t h
  have lastAt : e (Fin.last n)=j := movePhysicalToLast_last j
  have m : w (Fin.last n)≠0 := by
    change b (e (Fin.last n))≠0
    rwa [lastAt]
  have c : nodes V (Fin.last n)=1 := by
    have q := erk_permute_phi A e (.leaf ◂ .leaf)
    have h : nodes V=nodes A ∘ e := by simpa only [Φ,one_mul] using q
    rw [h]
    change nodes A (e (Fin.last n))=1
    rwa [lastAt]
  obtain ⟨st',_,_,ord',zero⟩ := strict_literal_last_seed_absorption st ord enough m c
  exact ⟨literalLastFirstSeedAbsorb V w,w,st',ord',zero⟩

#print axioms strict_move_unused_stage_last
#print axioms strict_unused_live_unit_aligns

end
end RKResearch.Certified.Graded.Reverse
