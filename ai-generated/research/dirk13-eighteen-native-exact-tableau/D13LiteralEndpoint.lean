module

public import D13OldBankShift
public import D13RestoreLiteral
public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Tail

open RKResearch FiniteRootedTree Polynomial D13RationalRoot
open RKResearch.Certified.Graded.DIRK13Density DIRK13Old DIRK13Hermite
open DIRK13Hermite.LiteralFold
open scoped Polynomial Matrix BigOperators FiniteRootedTree
open DualMoment11.Jacobi (primitive)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

abbrev Stages := Sum (Fin 8) (Fin 10)
def chronological : Stages ≃ Fin 18 :=
  (Equiv.sumCongr (Equiv.refl (Fin 8)) (Fin.revPerm (n:=10))).trans finSumFinEquiv

private theorem chronoL (i : Fin 8) : (chronological (.inl i)).val=i.val := rfl
private theorem chronoR (i : Fin 10) : (chronological (.inr i)).val=8+i.rev.val := rfl

private theorem relabeled_order {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι≃κ) (A : Matrix ι ι ℝ) (b : ι→ℝ) (n : ℕ) (H : HasOrder n A b) :
    HasOrder n (A.submatrix e.symm e.symm) (b ∘ e.symm) := by
  have mul (v : ι→ℝ) :
      (A*ᵥv) ∘ e.symm=(A.submatrix e.symm e.symm)*ᵥ(v ∘ e.symm) := by
    funext i
    change (∑ j : ι,A (e.symm i) j*v j)=∑ j : κ,A (e.symm i) (e.symm j)*v (e.symm j)
    exact (e.symm.sum_comp (fun j : ι=>A (e.symm i) j*v j)).symm
  have phi (t : FiniteRootedTree) : Φ t (A.submatrix e.symm e.symm)=Φ t A ∘ e.symm := by
    induction t with
    | leaf => rfl
    | butcherProduct t u ht hu =>
      change Φ t (A.submatrix e.symm e.symm)*
        (A.submatrix e.symm e.symm*ᵥΦ u (A.submatrix e.symm e.symm)) =
        (Φ t A*(A*ᵥΦ u A)) ∘ e.symm
      rw [ht,hu,←mul]
      rfl
  intro t ht
  rw [phi t]
  have dot : (b ∘ e.symm) ⬝ᵥ (Φ t A ∘ e.symm)=b ⬝ᵥ Φ t A :=
    e.symm.sum_comp (fun j=>b j*Φ t A j)
  rw [dot]
  exact H t ht

private theorem literal_tri {r : Fin 4→ℝ} (N : M10)
    (lower : ∀ i j,j < i → N i j=0) (C : Fin 10→ℝ) :
    ((foldMatrix (actualOldA r) N (actualOldD r) C).submatrix
      chronological.symm chronological.symm).IsLowerTriangular := by
  have L (i j : Stages) (h : chronological i < chronological j) :
      foldMatrix (actualOldA r) N (actualOldD r) C i j=0 := by
    rcases i with i|i <;> rcases j with j|j
    · rw [left_left_entry]
      apply actual_old_tri
      change (chronological (Sum.inl i)).val < (chronological (Sum.inl j)).val at h
      change i.val < j.val
      simpa only [chronoL] using h
    · exact left_right_zero _ _ _ _ _ _
    · change (chronological (Sum.inr i)).val < (chronological (Sum.inl j)).val at h
      rw [chronoR,chronoL] at h
      have hj := j.isLt
      omega
    · rw [right_right_entry]
      apply lower
      change (chronological (Sum.inr i)).val < (chronological (Sum.inr j)).val at h
      rw [chronoR,chronoR] at h
      exact Fin.rev_lt_rev.mp (show i.rev < j.rev by change i.rev.val < j.rev.val; omega)
  intro i j h
  exact L _ _ (by simpa using h)

theorem literal_fold_exact (x : V8) (S : SelectedRoot x) {r : Fin 4→ℝ}
    (R : DensityRoots x r)
    (pure : ∀ p : ℝ[X],p.natDegree≤12 →
      quad (cardWeight (actualNodes x r)) (actualNodes x r) p=integral01 p)
    (bad : 14*quad (cardWeight (actualNodes x r)) (actualNodes x r) ((1-X)^13) < 1) :
    ∃ N : M10, LiteralRestoration x r N ∧
      HasOrder 13 (foldMatrix (actualOldA r) N (actualOldD r) (newC x r)) (fullOutput x r) ∧
      ¬ HasOrder 14 (foldMatrix (actualOldA r) N (actualOldD r) (newC x r)) (fullOutput x r) := by
  obtain ⟨N,V⟩ := actual_restored_reads x S R pure bad
  let A := foldMatrix (actualOldA r) N (actualOldD r) (newC x r)
  let b := fullOutput x r
  have G := literal_old_poles (density_roots_tight x S.inBox R)
  have a0 := actual_a_nonzero (density_roots_tight x S.inBox R)
  have oldC : cold A=actualOldC r :=
    (fold_clock_old _ _ _ _).trans (actualOld_rowsum r G)
  have newClock : cnew A=newC x r :=
    fold_clock_new _ _ _ _ (actualOld_one r G)
  have yClock : ynew A=newX x r := by
    change 1-cnew A=newX x r
    rw [newClock,reflect_eq]
  obtain ⟨C0,C5,C7⟩ := old_copy_clocks r a0
  have clock : nodes A=fullClocks x r (actualOldC r) := by
    funext i
    rcases i with i|i
    · exact congrFun oldC i
    · exact congrFun newClock i
  have q := output_both x r (actualOldC r) C0 C5 C7 pure bad
  have mid (j : Nat) : new (moment A b j)=physW x r j := by
    funext i
    simp only [moment,clock,b,fullOutput,fullClocks,Sum.elim_inr,physW,
      new_apply,newC,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.one_apply,sub_sub_cancel]
  have rd : Dactual A b N=physDef x r N := by
    funext j
    simp only [Dactual,physDef,mid]
  have F : Physical A (actualOldA r) N (actualOldD r) b (physG x r) (physH x r) 0 5 7 :=
    { decDegree := actualOld_degree r
      oldAction := fold_old _ _ _ _
      newAction := by intro v; rw [excess_apply,newClock]; exact fold_new _ _ _ _ v
      copyE := by intro v i hi; rw [oldC]; exact physical_old_copy_e r a0 G v i hi
      copyJ := by intro v i hi; rw [oldC]; exact physical_old_copy_j r a0 G v i hi
      weightSupport := old_weight_support x r
      poly := by
        rw [newClock,oldC,C0,C5,C7,yClock]
        simpa only [reflect_eq,physG,physH] using literal_copy_pay x S R
      laws := by rw [yClock]; exact V.laws
      reads := by rw [yClock,rd]; exact V.scalarReads
      quad := by rw [clock]; exact q.1 }
  have low : LowDecoder A (actualOldA r) N (actualOldD r) 0 5 7 :=
    { sigma := restoreSource r
      restore := by rw [newClock,restorePrim_eq]; exact V.restoreValue
      restoreCopy := by
        intro i hi
        rw [restorePrim_eq,oldC]
        rcases hi with z|z|z <;> subst i
        · rw [C0]; exact (restore_at_zero r).1
        · rw [C5]; exact (restore_at_a r).1
        · rw [C7]; exact (restore_at_b r).1
      trace := physical_old_trace r a0 G }
  have defect : (14:ℝ)*row b ((nodes A)^13)≠1 := by rw [clock]; exact q.2.ne
  obtain ⟨h13,h14⟩ := F.realFoldExact low defect
  exact ⟨N,V,h13,h14⟩

/-- Unconditional twelve-node / eighteen-physical-stage real ordinary
DIRK endpoint. The eighteen coefficient rows are chronological and
lower triangular. The same tableau has order 13 and fails order 14. -/
theorem real_dirk13_exact_eighteen :
    ∃ (A : Matrix (Fin 18) (Fin 18) ℝ) (b : Fin 18→ℝ),
      A.IsLowerTriangular ∧ HasOrder 13 A b ∧ ¬ HasOrder 14 A b := by
  obtain ⟨x,r,S,R,_,qp,bad⟩ := exists_actual_scalar_rule
  obtain ⟨N,V,h13,h14⟩ := literal_fold_exact x S R qp bad
  let A := foldMatrix (actualOldA r) N (actualOldD r) (newC x r)
  let b := fullOutput x r
  let A' := A.submatrix chronological.symm chronological.symm
  let b' := b ∘ chronological.symm
  refine ⟨A',b',literal_tri N V.zeroUpperReversed _,relabeled_order chronological A b 13 h13,?_⟩
  intro h
  apply h14
  have e := relabeled_order chronological.symm A' b' 14 h
  have aeq : A'.submatrix chronological.symm.symm chronological.symm.symm=A := by
    ext i j
    simp [A',Matrix.submatrix_apply]
  have beq : b' ∘ chronological.symm.symm=b := by
    funext i
    simp [b']
  rw [aeq,beq] at e
  exact e

#print axioms literal_fold_exact
#print axioms real_dirk13_exact_eighteen

end
end RKResearch.Certified.Graded.DIRK13Tail
