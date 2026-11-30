module

public import RealAttach

@[expose] public section

namespace ERK12Native.Attach
open RKResearch RawFold PhysicalSource SourceBudget Finset
open ERK12Native.Root
open scoped Matrix

set_option maxRecDepth 15000
set_option maxHeartbeats 500000

theorem headWeight (v s : ℝ) (i : Fin 9) : RawFold.rawb v s (firstTag i)=0 := by
  have hc := List.all_eq_true.mp headWeightsZeroOK i.val (List.mem_range.mpr i.isLt)
  have hd : (RawFold.rawB.den:ℝ)≠0 := by exact_mod_cast (Int.ne_of_gt RawFold.rawB_den)
  have h := Reading.eqSound v s hd (by norm_num : ((1:Int):ℝ)≠0) hc
  exact h.trans (zero_value v s)

theorem model_raw {v s : ℝ} (r : RootAt v s) :
    Matrix.reindex rawSplit rawSplit (model r).mat=RawFold.rawA v s := by
  ext i j
  obtain ⟨i,rfl⟩ := rawSplit.surjective i
  obtain ⟨j,rfl⟩ := rawSplit.surjective j
  change (model r).mat (rawSplit.symm (rawSplit i)) (rawSplit.symm (rawSplit j))=_
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases i <;> cases j <;>
    simp only [Model.mat,model,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,split_left,split_right]
  · rfl
  · symm
    apply RawFold.raw_strict
    have := ‹Fin 9›.isLt
    change (‹Fin 9›).val≤9+(‹Fin 20›).val
    omega
  · rfl
  · rfl

theorem model_weights {v s : ℝ} (r : RootAt v s) :
    (model r).mass ∘ rawSplit.symm=RawFold.rawb v s := by
  funext j
  obtain ⟨i,rfl⟩ := rawSplit.surjective j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  cases i with
  | inl i => simpa [Model.mass,split_left] using (headWeight v s i).symm
  | inr i =>
    rw [split_right]
    rfl

private theorem reindex_mulVec {F G : Type*} [Fintype F] [Fintype G]
    (e : F ≃ G) (A : Matrix F F ℝ) (v : F→ℝ) :
    Matrix.reindex e e A *ᵥ (v ∘ e.symm)=(A *ᵥ v) ∘ e.symm := by
  have h : (v ∘ e.symm) ∘ e.symm.symm=v := by
    funext i
    simp only [Function.comp_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  change A.submatrix e.symm e.symm *ᵥ (v ∘ e.symm)=_
  rw [Matrix.submatrix_mulVec_equiv A (v ∘ e.symm) e.symm e.symm,h]

private theorem reindex_phi {F G : Type*} [Fintype F] [Fintype G]
    (e : F≃G) (A : Matrix F F ℝ) (t : FiniteRootedTree) :
    Φ t (Matrix.reindex e e A)=Φ t A ∘ e.symm := by
  induction t with
  | leaf => rfl
  | butcherProduct a b ha hb =>
    funext i
    change Φ a (Matrix.reindex e e A) i*
      (Matrix.reindex e e A *ᵥ Φ b (Matrix.reindex e e A)) i =
      Φ a A (e.symm i)*(A *ᵥ Φ b A) (e.symm i)
    rw [congrFun ha i,hb,reindex_mulVec]
    rfl

theorem raw_order_from_payments {v s : ℝ} (r : RootAt v s) (p : (model r).Payments) :
    HasOrder 12 (RawFold.rawA v s) (RawFold.rawb v s) := by
  rw [←model_raw r,←model_weights r]
  intro t ht
  rw [reindex_phi]
  have hd : (model r).mass ∘ rawSplit.symm ⬝ᵥ (Φ t (model r).mat ∘ rawSplit.symm) =
    (model r).mass ⬝ᵥ Φ t (model r).mat := by
    unfold dotProduct
    exact Equiv.sum_comp rawSplit.symm (fun i => (model r).mass i*Φ t (model r).mat i)
  rw [hd]
  exact (model r).hasOrder p t ht

end ERK12Native.Attach
#print axioms ERK12Native.Attach.U_read
#print axioms ERK12Native.Attach.B_read
#print axioms ERK12Native.Attach.raw_order_from_payments
