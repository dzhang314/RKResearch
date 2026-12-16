module

public import RKCert.ReviewedNative.Chronological.RationalCofactorBudget
public import RKCert.ReviewedNative.Chronological.RationalPencilRead
import Lean.Elab.Tactic.Omega

public section

/-! # A constant pivot row loses at most one sampled kernel direction -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial

/-- Appending one constant read removes at most one kernel direction. -/
theorem pencilRowStack_one_row_kernel_loss
    {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    (A : Matrix α β K) (B : Matrix Unit β K) :
    finrank K A.mulVecLin.ker - 1 ≤ finrank K (pencilRowStack A B).mulVecLin.ker := by
  let H := A.mulVecLin.ker
  let G := B.mulVecLin
  let F := G.domRestrict H
  have cost := F.finrank_range_add_finrank_ker
  have target : finrank K (Unit → K) = 1 := by simp [finrank_fintype_fun_eq_card]
  have rank : finrank K F.range ≤ 1 := (Submodule.finrank_le _).trans_eq target
  have ker : finrank K F.ker = finrank K (H ⊓ G.ker : Submodule K (β → K)) := by
    change finrank K (G.domRestrict H).ker = _
    rw [LinearMap.ker_domRestrict,(H.equivSubtypeMap (G.ker.comap H.subtype)).finrank_eq,
      Submodule.map_comap_subtype,inf_comm]
  rw [pencilRowStack_ker]
  change finrank K H - 1 ≤ finrank K (H ⊓ G.ker : Submodule K (β → K))
  omega

/-- Rows that use the parameter are unchanged when one constant
coordinate pivot is appended. -/
@[expose] def oneRowAugmentedVariables {α : Type*} (R : Finset α) : Finset (α ⊕ Unit) :=
  R.map ⟨Sum.inl, Sum.inl_injective⟩

@[simp] theorem oneRowAugmentedVariables_inl {α : Type*} (R : Finset α) (i : α) :
    Sum.inl i ∈ oneRowAugmentedVariables R ↔ i ∈ R := by
  simp [oneRowAugmentedVariables]

@[simp] theorem oneRowAugmentedVariables_inr {α : Type*} (R : Finset α) (i : Unit) :
    Sum.inr i ∉ oneRowAugmentedVariables R := by
  rintro h
  obtain ⟨_,_,h⟩ := Finset.mem_map.mp h
  cases h

/-- Every selected square cofactor with one appended constant row
inherits the same finite losses and the mixed infinity loss of
the original chain, weakened by one direction. -/
theorem affine_one_row_augmented_minor_charges
    {K α β : Type*} [Field K] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β K[X]) (B : Matrix Unit β K)
    (R : Finset α) (S : Finset K) (rows : β → α ⊕ Unit)
    (degree : ∀ i j, (A i j).natDegree ≤ if i ∈ R then 1 else 0) :
    let P := pencilRowStack A (B.map C)
    let RR := oneRowAugmentedVariables R
    let Q := P.submatrix rows id
    let T := Finset.univ.filter (fun i => rows i ∈ RR)
    (∏ a ∈ S, (X-C a)^(finrank K (A.map (evalRingHom a)).mulVecLin.ker-1)) ∣ Q.det ∧
    (Q.det ≠ 0 → Q.det.natDegree +
      (finrank K (affineLeading A R).mulVecLin.ker-1) ≤ T.card) := by
  classical
  intro P RR Q T
  have sample (a : K) :
      P.map (evalRingHom a) = pencilRowStack (A.map (evalRingHom a)) B := by
    ext i j
    rcases i with i | i
    · simp only [P,Matrix.map_apply,pencilRowStack_inl]
    · simp only [P,Matrix.map_apply,pencilRowStack_inr]
      change (C (B i j)).eval a = B i j
      exact eval_C
  have leading : affineLeading P RR = pencilRowStack (affineLeading A R) B := by
    ext i j
    rcases i with i | i
    · change (P (Sum.inl i) j).coeff (if Sum.inl i ∈ RR then 1 else 0) =
        (pencilRowStack (affineLeading A R) B) (Sum.inl i) j
      simp only [P,RR,pencilRowStack_inl,oneRowAugmentedVariables_inl]
      rfl
    · change (P (Sum.inr i) j).coeff (if Sum.inr i ∈ RR then 1 else 0) =
        (pencilRowStack (affineLeading A R) B) (Sum.inr i) j
      simp only [P,RR,pencilRowStack_inr,oneRowAugmentedVariables_inr,ite_false,
        Matrix.map_apply,coeff_C_zero]
  have d (i j) : (P i j).natDegree ≤ if i ∈ RR then 1 else 0 := by
    rcases i with i | i
    · simpa only [P,RR,pencilRowStack_inl,oneRowAugmentedVariables_inl] using degree i j
    · simp [P,RR,pencilRowStack_inr]
  constructor
  · have all := subminor_sample_factors_dvd P S rows (Function.Embedding.refl β)
    change (∏ a ∈ S, (X-C a)^(finrank K (P.map (evalRingHom a)).mulVecLin.ker-
      (Fintype.card β-Fintype.card β))) ∣ Q.det at all
    rw [Nat.sub_self] at all
    simp only [Nat.sub_zero] at all
    apply (Finset.prod_dvd_prod_of_dvd _ _ (fun a _ => pow_dvd_pow _ ?_)).trans all
    rw [sample]
    exact pencilRowStack_one_row_kernel_loss _ B
  · intro nz
    have ctrl (i j) : (Q i j).natDegree ≤ if i ∈ T then 1 else 0 := by
      simpa only [Q,Matrix.submatrix_apply,id_eq,T,Finset.mem_filter,Finset.mem_univ,true_and]
        using d (rows i) j
    have comp : affineLeading Q T = (affineLeading P RR).submatrix rows id := by
      ext i j
      change (P (rows i) j).coeff (if i ∈ T then 1 else 0) =
        (P (rows i) j).coeff (if rows i ∈ RR then 1 else 0)
      simp [T]
    have cap := affine_minor_degree_loss Q T ctrl nz
    rw [comp] at cap
    have loss₁ : finrank K (affineLeading A R).mulVecLin.ker-1 ≤
        finrank K (affineLeading P RR).mulVecLin.ker := by
      rw [leading]
      exact pencilRowStack_one_row_kernel_loss _ B
    have loss₂ := submatrix_kernel_loss (affineLeading P RR) rows (Function.Embedding.refl β)
    simp only [Nat.sub_self,Nat.sub_zero] at loss₂
    exact (Nat.add_le_add_left (loss₁.trans loss₂) Q.det.natDegree).trans cap

end RKResearch.Certified.Graded.Chronological
