module

public import ERKUnaryDefectRepair
public import ERKLastTwoPairFold

@[expose] public section

/-! # Adjacent terminal rows with zero mutual taps may be exchanged -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

/-- Relabel genuine numerical rooted columns with an actual permutation. -/
theorem erk_permute_phi {m : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (e : Equiv.Perm (Fin m)) (t : FiniteRootedTree) :
    Φ t (A.submatrix e e)=Φ t A ∘ e := by
  induction t with
  | leaf => rfl
  | butcherProduct a d ia id =>
    rw [show Φ (a ◂ d) (A.submatrix e e)=Φ a (A.submatrix e e)*
        (A.submatrix e e *ᵥ Φ d (A.submatrix e e)) from rfl,
      ia,id,Matrix.submatrix_mulVec_equiv]
    have comp : (Φ d A ∘ e) ∘ e.symm=Φ d A := by
      funext i
      simp only [Function.comp_apply,Equiv.apply_symm_apply]
    rw [comp]
    rfl

theorem erk_permute_row {m : ℕ} (e : Equiv.Perm (Fin m)) (w v : Fin m → K) :
    row (w ∘ e) (v ∘ e)=row w v := by
  simp only [row_apply,dotProduct,Function.comp_apply]
  exact Equiv.sum_comp e (fun i=>w i*v i)

/-- This relabeling preserves both actual order and exactly the given
unary defect, not a different or invented scalar order condition. -/
theorem erk_permute_unary_grade {m p : ℕ} {A : Matrix (Fin m) (Fin m) K}
    {b η : Fin m → K} {κ : K} (e : Equiv.Perm (Fin m))
    (previous : HasOrder (p-1) A b) (gap : HasOnlyUnaryDefect p A b η κ)
    (pay : η∈annih (treeSpace A (p-3))) :
    HasOrder (p-1) (A.submatrix e e) (b ∘ e) ∧
      HasOnlyUnaryDefect p (A.submatrix e e) (b ∘ e) (η ∘ e) κ ∧
      (η ∘ e)∈annih (treeSpace (A.submatrix e e) (p-3)) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    change (t.factorial : K)*row (b ∘ e) (Φ t (A.submatrix e e))=1
    rw [erk_permute_phi,erk_permute_row]
    exact previous t ht
  · intro t ht
    have d : unaryDefectRead (A.submatrix e e) (η ∘ e) t=unaryDefectRead A η t := by
      cases t with
      | leaf => rfl
      | butcherProduct left right =>
        cases left with
        | leaf => simp only [unaryDefectRead,erk_permute_phi,erk_permute_row]
        | butcherProduct a d => rfl
    change (t.factorial : K)*(row (b ∘ e) (Φ t (A.submatrix e e))+
      κ*unaryDefectRead (A.submatrix e e) (η ∘ e) t)=1
    rw [erk_permute_phi,erk_permute_row,d]
    exact gap t ht
  · apply mem_annih.mpr
    have cut : treeSpace (A.submatrix e e) (p-3) ≤ LinearMap.ker (row (η ∘ e)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,ht,rfl⟩
      change row (η ∘ e) (Φ t (A.submatrix e e))=0
      rw [erk_permute_phi,erk_permute_row]
      exact mem_annih.mp pay _ (Φ_mem_treeSpace _ _ ht)
    exact fun _ h => LinearMap.mem_ker.mp (cut h)

/-- Only the penultimate-to-terminal tap is relevant for strictness
under swapping these two literal last slots. -/
theorem strict_swap_last_two {n : ℕ} {A : Matrix (Fin (n+2)) (Fin (n+2)) K}
    (strict : ∀ i j, i ≤ j → A i j=0)
    (zeroTap : A (pairLast n) (pairPenult n)=0) :
    let e : Equiv.Perm (Fin (n+2)) := Equiv.swap (pairPenult n) (pairLast n)
    ∀ i j, i ≤ j → (A.submatrix e e) i j=0 := by
  let p := pairPenult n
  let t := pairLast n
  let e : Equiv.Perm (Fin (n+2)) := Equiv.swap p t
  change ∀ i j, i ≤ j → A (e i) (e j)=0
  have upper (i : Fin (n+2)) (diff : i≠t) : i ≤ p := by
    change i.val ≤ n
    have notEnd : i.val≠n+1 := fun h=>diff (Fin.ext h)
    have h := i.isLt
    omega
  intro i j ij
  by_cases iT : i=t
  · subst i
    have jT : j=t := le_antisymm (Fin.le_last j) ij
    subst j
    simp only [e,Equiv.swap_apply_right,strict _ _ le_rfl]
  · by_cases iP : i=p
    · subst i
      by_cases jT : j=t
      · subst j
        simp only [e,Equiv.swap_apply_left,Equiv.swap_apply_right,zeroTap,p,t]
      · have jp : j=p := le_antisymm (upper j jT) ij
        subst j
        simp only [e,Equiv.swap_apply_left,strict _ _ le_rfl]
    · rw [show e i=i from Equiv.swap_apply_of_ne_of_ne iP iT]
      by_cases jT : j=t
      · subst j
        rw [show e t=p from Equiv.swap_apply_right p t]
        exact strict _ _ (upper i iT)
      · by_cases jP : j=p
        · subst j
          rw [show e p=t from Equiv.swap_apply_left p t]
          exact strict _ _ (Fin.le_last i)
        · rw [show e j=j from Equiv.swap_apply_of_ne_of_ne jP jT]
          exact strict _ _ ij

#print axioms erk_permute_unary_grade
#print axioms strict_swap_last_two

end
end RKResearch.Certified.Graded.Reverse
