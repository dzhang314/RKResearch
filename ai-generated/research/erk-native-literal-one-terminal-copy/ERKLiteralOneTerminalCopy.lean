module

public import ERKUnaryDefectRepair
public import ERKLastTwoPairFold
public import ERKAffinePrefixTreeImage

@[expose] public section

/-! # Genuine literal final-copy fold and its exact physical advance -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n s p : ℕ}

/-- Append a genuine copy of an earlier physical coordinate. -/
def literalTerminalCopy (x : Fin n) (u : Fin n→K) : Fin (n+1)→K := Fin.snoc u (u x)

/-- Preserve the literal original prefix weights and move only the
terminal weight to its original earlier copy representative. -/
def literalTerminalFold (x : Fin n) (b : Fin (n+1)→K) : Fin n→K :=
  prefixRestrict (Nat.le_succ n) b+b (Fin.last n) • coordinate x

/-- Original terminal advance minus the earlier copied advance. -/
def literalTerminalDiscrepancy (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (x : Fin n) : Fin n→K :=
  prefixRestrict (Nat.le_succ n) (A (Fin.last n)-A x.castSucc)

omit [Field K] in
@[simp] theorem literalTerminalCopy_prefix_apply (x : Fin n) (u : Fin n→K) (i : Fin n) :
    literalTerminalCopy x u i.castSucc=u i := Fin.snoc_castSucc ..

omit [Field K] in
@[simp] theorem literalTerminalCopy_tail_apply (x : Fin n) (u : Fin n→K) :
    literalTerminalCopy x u (Fin.last n)=u x := Fin.snoc_last ..

theorem prefix_restrict_literalTerminalCopy (x : Fin n) (u : Fin n→K) :
    prefixRestrict (Nat.le_succ n) (literalTerminalCopy x u)=u := by
  funext i
  exact literalTerminalCopy_prefix_apply x u i

theorem literalTerminalCopy_restrict (x : Fin n) (v : Fin (n+1)→K)
    (echo : v (Fin.last n)=v x.castSucc) :
    literalTerminalCopy x (prefixRestrict (Nat.le_succ n) v)=v := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · exact (literalTerminalCopy_tail_apply x _).trans echo.symm
  · exact literalTerminalCopy_prefix_apply x _ j

theorem literalTerminalCopy_mul (x : Fin n) (u v : Fin n→K) :
    literalTerminalCopy x (u*v)=literalTerminalCopy x u*literalTerminalCopy x v := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [literalTerminalCopy_tail_apply,Pi.mul_apply]
  · simp only [literalTerminalCopy_prefix_apply,Pi.mul_apply]

theorem literalTerminalCopy_diag (x : Fin n) {c : Fin (n+1)→K}
    (echo : c (Fin.last n)=c x.castSucc) (u : Fin n→K) :
    literalTerminalCopy x (diag (prefixRestrict (Nat.le_succ n) c) u)=diag c (literalTerminalCopy x u) := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [literalTerminalCopy_tail_apply,diag_apply,prefixRestrict_apply]
    change c x.castSucc*u x=c (Fin.last n)*u x
    rw [echo]
  · simp only [literalTerminalCopy_prefix_apply,diag_apply,prefixRestrict_apply]
    rfl

theorem literalTerminalFold_read (x : Fin n) (b : Fin (n+1)→K) (u : Fin n→K) :
    row (literalTerminalFold x b) u=row b (literalTerminalCopy x u) := by
  have q : row (literalTerminalFold x b) u=row (prefixRestrict (Nat.le_succ n) b) u+b (Fin.last n)*u x := by
    have c : row (coordinate x) u=u x := by rw [row_apply,dotProduct_comm,←row_apply,row_coordinate]
    change ((prefixRestrict (Nat.le_succ n) b+b (Fin.last n) • coordinate x) ⬝ᵥ u)=_
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    change row (prefixRestrict (Nat.le_succ n) b) u+b (Fin.last n)*row (coordinate x) u=_
    rw [c]
  rw [q]
  simp only [row_apply,dotProduct,Fin.sum_univ_castSucc,literalTerminalCopy_prefix_apply,
    literalTerminalCopy_tail_apply]
  rfl

/-- Literal leading restriction maps the full actual tree-space span
onto the corresponding true tree space of any strict prefix. -/
theorem strict_prefix_treeSpace_eq_image
    {A : Matrix (Fin s) (Fin s) K} (st : ∀ i j,i≤j → A i j=0)
    (h : n≤s) (g : ℕ) :
    treeSpace (prefixMatrix A h) g=(treeSpace A g).map (prefixRestrict h) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨Φ t A,Φ_mem_treeSpace A t ht,(Φ_prefix st h t).symm⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change prefixRestrict h (Φ t A)∈treeSpace (prefixMatrix A h) g
    rw [←Φ_prefix st h t]
    exact Φ_mem_treeSpace _ t ht

section Advance
variable {A : Matrix (Fin (n+1)) (Fin (n+1)) K}

private theorem literalTerminal_mat_row (st : ∀ i j,i≤j → A i j=0)
    (x : Fin n) (u : Fin n→K) (i : Fin (n+1)) :
    mat A (literalTerminalCopy x u) i=row (prefixRestrict (Nat.le_succ n) (A i)) u := by
  change (∑ j : Fin (n+1),A i j*literalTerminalCopy x u j)=_
  rw [Fin.sum_univ_castSucc,st i _ (Fin.le_last i),zero_mul,add_zero]
  simp only [literalTerminalCopy_prefix_apply,row_apply,dotProduct,prefixRestrict_apply]
  rfl

/-- The entire original advance differs from the copied strict
prefix advance only at the original literal terminal. -/
theorem literalTerminalCopy_advance (st : ∀ i j,i≤j → A i j=0) (x : Fin n) (u : Fin n→K) :
    mat A (literalTerminalCopy x u)=
      literalTerminalCopy x (mat (prefixMatrix A (Nat.le_succ n)) u)+
        row (literalTerminalDiscrepancy A x) u • coordinate (K:=K) (Fin.last n) := by
  let B := prefixMatrix A (Nat.le_succ n)
  have pre : prefixRestrict (Nat.le_succ n) (mat A (literalTerminalCopy x u))=mat B u := by
    have e := prefix_mulVec st (Nat.le_succ n) (literalTerminalCopy x u)
    rw [prefix_restrict_literalTerminalCopy] at e
    exact e.symm
  have err : mat A (literalTerminalCopy x u) (Fin.last n)-mat B u x=
      row (literalTerminalDiscrepancy A x) u := by
    rw [literalTerminal_mat_row st]
    change row (prefixRestrict (Nat.le_succ n) (A (Fin.last n))) u-
      row (prefixRestrict (Nat.le_succ n) (A x.castSucc)) u=_
    rw [literalTerminalDiscrepancy,map_sub]
    simp only [row_apply,sub_dotProduct]
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · have last : coordinate (K:=K) (Fin.last n) (Fin.last n)=1 := by classical simp [coordinate]
    simp only [literalTerminalCopy_tail_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,last,mul_one]
    linear_combination err
  · have zero : coordinate (K:=K) (Fin.last n) j.castSucc=0 := by classical simp [coordinate]
    simp only [literalTerminalCopy_prefix_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero,mul_zero,add_zero]
    exact congrFun pre j

theorem literalTerminalCopy_advance_read (st : ∀ i j,i≤j → A i j=0)
    (x : Fin n) (u : Fin n→K) (z : Fin (n+1)→K) :
    row z (mat A (literalTerminalCopy x u))-
      row (literalTerminalFold x z) (mat (prefixMatrix A (Nat.le_succ n)) u)=
      z (Fin.last n)*row (literalTerminalDiscrepancy A x) u := by
  rw [literalTerminalCopy_advance st,literalTerminalFold_read,map_add,map_smul,
    row_coordinate,smul_eq_mul,add_sub_cancel_left,mul_comm]

/-- Exact literal-terminal profile equality up to size p is enough to
transfer ordinary order p to the literal strict prefix. -/
theorem literalTerminalFold_hasOrder (st : ∀ i j,i≤j → A i j=0) {b : Fin (n+1)→K}
    (ho : HasOrder p A b) (x : Fin n)
    (echo : ∀ t : FiniteRootedTree, (t.order : ℕ)≤p → Φ t A (Fin.last n)=Φ t A x.castSucc) :
    HasOrder p (prefixMatrix A (Nat.le_succ n)) (literalTerminalFold x b) := by
  intro t ht
  change (t.factorial : K)*row (literalTerminalFold x b) (Φ t (prefixMatrix A (Nat.le_succ n)))=1
  rw [Φ_prefix st,literalTerminalFold_read,literalTerminalCopy_restrict x _ (echo t ht)]
  exact ho t ht

end Advance

#print axioms literalTerminalFold_hasOrder
#print axioms literalTerminalCopy_advance
#print axioms literalTerminalCopy_advance_read
#print axioms strict_prefix_treeSpace_eq_image

end
end RKResearch.Certified.Graded.Reverse
