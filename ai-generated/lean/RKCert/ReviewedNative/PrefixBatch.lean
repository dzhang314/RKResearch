module
public import RKCert.ReviewedNative.PrefixRowModule

@[expose] public section
namespace RKResearch.Certified.PrefixBatch
open RKResearch FiniteRootedTree PrefixRowModule
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {R : Type*} [CommSemiring R] {ι κ : Type*} [Fintype ι] [Fintype κ]

def restrictPrefix (p : ℕ) : Prefix R (p+1) →ₗ[R] Prefix R p where
  toFun f := fun t => f ⟨t.val,t.property.trans (Nat.le_succ p)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_output (A : Matrix ι ι R) (b : ι → R) (p : ℕ) :
    restrictPrefix p (outputPrefix A b (p+1)) = outputPrefix A b p := rfl

/-- Feasible lower prefixes always extend to the next order.
No assumption on the coefficient ring or finiteness of the module. -/
theorem restrict_feasible (p : ℕ) :
    (feasible R (p+1)).map (restrictPrefix p) = feasible R p := by
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    obtain ⟨s,A,b,rfl⟩ := (realizable_iff_mem f).mpr hf
    rw [restrict_output]
    exact outputPrefix_mem A b p
  · intro f hf
    obtain ⟨s,A,b,rfl⟩ := (realizable_iff_mem f).mpr hf
    exact ⟨_,outputPrefix_mem A b (p+1),restrict_output A b p⟩

def appendBatch (A : Matrix ι ι R) (B : Matrix κ ι R) : Matrix (ι⊕κ) (ι⊕κ) R :=
  Matrix.fromBlocks A 0 B 0

theorem appendBatch_old (A : Matrix ι ι R) (B : Matrix κ ι R) (t : FiniteRootedTree) :
    Φ t (appendBatch A B) ∘ Sum.inl = Φ t A := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    funext i
    simp only [Function.comp_apply,Φ,Pi.mul_apply] at *
    have h : (Φ t (appendBatch A B)) (Sum.inl i) = Φ t A i := congrFun ht i
    rw [h]
    have hact : appendBatch A B *ᵥ Φ u (appendBatch A B) =
        Sum.elim (A*ᵥ(Φ u (appendBatch A B)∘Sum.inl))
          (B*ᵥ(Φ u (appendBatch A B)∘Sum.inl)) := by
      change Matrix.fromBlocks A (0:Matrix ι κ R) B (0:Matrix κ κ R) *ᵥ _ = _
      rw [Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,add_zero,add_zero]
    rw [hact,hu]
    rfl

theorem appendBatch_extension (A : Matrix ι ι R) (B : Matrix κ ι R)
    (t : FiniteRootedTree) (i : κ) :
    (appendBatch A B *ᵥ Φ t (appendBatch A B)) (Sum.inr i) = B i ⬝ᵥ Φ t A := by
  change (Matrix.fromBlocks A (0:Matrix ι κ R) B
    (0:Matrix κ κ R) *ᵥ Φ t (appendBatch A B)) (Sum.inr i) = _
  rw [Matrix.fromBlocks_mulVec]
  change (B *ᵥ (Φ t (appendBatch A B)∘Sum.inl) +
    (0:Matrix κ κ R)*ᵥ(Φ t (appendBatch A B)∘Sum.inr)) i=_
  rw [Matrix.zero_mulVec,add_zero,appendBatch_old]
  rfl

theorem appendBatch_old_prefix (A : Matrix ι ι R) (B : Matrix κ ι R)
    (i : ι) (p : ℕ) : stagePrefix (appendBatch A B) (Sum.inl i) p = stagePrefix A i p :=
  funext fun t => congrFun (appendBatch_old A B t.val) i

theorem appendBatch_new_prefix (A : Matrix ι ι R) (B : Matrix κ ι R)
    (i : κ) (p : ℕ) :
    stagePrefix (appendBatch A B) (Sum.inr i) (p+1) = rootRow R (outputPrefix A (B i) p) := by
  funext t
  change Φ t.val (appendBatch A B) (Sum.inr i)=rootMonomial R (extend R (outputPrefix A (B i) p)) t.val
  rw [←rootMonomial_stage]
  apply rootMonomial_congr R _ _ _ _ t.property
  intro u hu
  rw [appendBatch_extension]
  simp [extend,hu,outputPrefix]

/-- Append any finite selected family of available root rows to an
explicit matrix. Old rows through the higher cutoff
are retained, and every new row uses only the old stages. -/
theorem append_available_erk_rows {s k p : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (hA : ∀ i j,i≤j → A i j=0)
    (z : Fin k → Prefix R p) (hz : ∀ j,z j∈(outputMap A p).range) :
    ∃ M : Matrix (Fin (s+k)) (Fin (s+k)) R,
      (∀ i j,i≤j → M i j=0) ∧
      (∀ i,stagePrefix M (finSumFinEquiv (Sum.inl i)) (p+1)=stagePrefix A i (p+1)) ∧
      (∀ j,stagePrefix M (finSumFinEquiv (Sum.inr j)) (p+1)=rootRow R (z j)) := by
  classical
  have hex (j : Fin k) : ∃ b,outputPrefix A b p=z j := by
    exact hz j
  choose B hB using hex
  let M := appendBatch A (Matrix.of B)
  let e := (finSumFinEquiv : Fin s ⊕ Fin k ≃ Fin (s+k)).symm
  refine ⟨M.submatrix e e,?_,?_,?_⟩
  · intro i j hij
    change M (e i) (e j) = 0
    have h : (finSumFinEquiv : Fin s ⊕ Fin k ≃ Fin (s+k)) (e i) ≤
      finSumFinEquiv (e j) := by simpa [e] using hij
    generalize e i = a at h ⊢
    generalize e j = b at h ⊢
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change a.val ≤ b.val at h
        exact hA a b h
      | inr b => rfl
    | inr a =>
      cases b with
      | inl b =>
        change s+a.val ≤ b.val at h
        have hb := b.isLt
        omega
      | inr b => rfl
  · intro i
    funext t
    change Φ t.val (M.submatrix e e) (finSumFinEquiv (Sum.inl i))=Φ t.val A i
    rw [←TreeOrderEquiv.stage e M]
    change Φ t.val M (e (finSumFinEquiv (Sum.inl i)))=_
    rw [show e (finSumFinEquiv (Sum.inl i))=Sum.inl i from Equiv.symm_apply_apply _ _]
    exact congrFun (appendBatch_old A (Matrix.of B) t.val) i
  · intro j
    have hn := appendBatch_new_prefix A (Matrix.of B) j p
    rw [show outputPrefix A ((Matrix.of B) j) p=z j from hB j] at hn
    rw [←hn]
    funext t
    change Φ t.val (M.submatrix e e) (finSumFinEquiv (Sum.inr j))=Φ t.val M (Sum.inr j)
    rw [←TreeOrderEquiv.stage e M]
    change Φ t.val M (e (finSumFinEquiv (Sum.inr j)))=_
    rw [show e (finSumFinEquiv (Sum.inr j))=Sum.inr j from Equiv.symm_apply_apply _ _]


/-- Append any finite selected family of root rows to a universal
lower-prefix explicit matrix. Old rows through the higher cutoff
are retained, and every new row uses only the old stages. -/
theorem append_chosen_erk_rows {s k p : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (hA : ∀ i j,i≤j → A i j=0)
    (hUniversal : (outputMap A p).range=feasible R p)
    (z : Fin k → Prefix R p) (hz : ∀ j,z j∈feasible R p) :
    ∃ M : Matrix (Fin (s+k)) (Fin (s+k)) R,
      (∀ i j,i≤j → M i j=0) ∧
      (∀ i,stagePrefix M (finSumFinEquiv (Sum.inl i)) (p+1)=stagePrefix A i (p+1)) ∧
      (∀ j,stagePrefix M (finSumFinEquiv (Sum.inr j)) (p+1)=rootRow R (z j)) := by
  apply append_available_erk_rows A hA z
  intro j
  rw [hUniversal]
  exact hz j

end
end RKResearch.Certified.PrefixBatch
