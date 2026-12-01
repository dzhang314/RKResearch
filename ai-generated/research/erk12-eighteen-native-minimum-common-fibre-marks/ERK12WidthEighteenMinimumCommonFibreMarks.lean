module
public import ERK12WidthEighteenMinimumCommonFibreReads

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- On the literal common fibre, the head and calibrated residual
cross at exactly the original first and later rows, respectively.
The same first row already sees the transverse cardinal. -/
theorem minimum_common_fibre_marks
    (strict : ∀ i j,i≤j→A i j=0)
    {t : Fin 18} (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (M : MinimumThreeUnitPlacedMasks A b t U)
    {a z : ℝ} (a0 : a≠0)
    {i : Fin 18} (iR : i∈minimumEightPrefixRows M) (ia : nodes A i=a)
    (head : w i≠0) (calibrated : z*w i=1)
    (first : ∀ j : Fin 18,j < i → ¬live U j → nodes A j≠a)
    (later : ∀ j∈minimumEightPrefixRows M,i < j → nodes A j=a → w j=0)
    {u v : ℝ} (transverse : u+v*w i≠0) :
    (∀ n ≤ 12,blockMatch (nodes A) w U a n ↔ n ≤ i.val) ∧
    (∀ n ≤ 12,blockMatch (nodes A) (1-z•w) U a n ↔
      ¬(∃ j∈minimumEightPrefixRows M,j.val<n ∧ i < j ∧ nodes A j=a)) ∧
    blockMatch (nodes A) (1:Fin 18→ℝ) U a i.val ∧
    ¬blockMatch (nodes A) (u•(1:Fin 18→ℝ)+v•w) U a (i.val+1) := by
  have i12 := ((minimum_eight_prefix_rows_actual M).2 i iR).1
  have reads := actual_minimum_common_fibre_two_literal_reads strict last prot M a0
    iR ia first later
  refine ⟨?_,?_,?_,?_⟩
  · intro n n12
    have e := reads 0 1 n12
    simp only [zero_smul,zero_add,one_smul,one_mul] at e
    rw [e]
    constructor
    · intro h
      exact Nat.le_of_not_gt (fun early=>head (h.1 early))
    · intro room
      exact ⟨fun early=>((Nat.not_lt_of_ge room) early).elim,fun _ _ _ _ _=>True.intro⟩
  · intro n n12
    have e := reads 1 (-z) n12
    have shape : (1:ℝ)•(1:Fin 18→ℝ)+(-z)•w=1-z•w := by
      rw [one_smul,neg_smul,sub_eq_add_neg]
    rw [shape] at e
    rw [e,neg_mul,calibrated,add_neg_cancel]
    constructor
    · rintro h ⟨j,jR,early,ij,ja⟩
      exact one_ne_zero (h.2 j jR early ij ja)
    · intro missing
      exact ⟨fun _=>rfl,fun j jR early ij ja=>(missing ⟨j,jR,early,ij,ja⟩).elim⟩
  · have e := reads 1 0 i12.le
    rw [one_smul,zero_smul,add_zero] at e
    refine e.mpr ⟨fun early=>((Nat.lt_irrefl _) early).elim,?_⟩
    intro j _ early ij _
    have both : i.val < j.val := ij
    omega
  · intro h
    have paid := (reads u v (n:=i.val+1) (by omega)).mp h
    exact transverse (paid.1 (Nat.lt_succ_self _))

#print axioms minimum_common_fibre_marks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
