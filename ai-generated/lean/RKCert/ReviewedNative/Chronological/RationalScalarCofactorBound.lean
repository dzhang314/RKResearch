module

public import RKCert.ReviewedNative.Chronological.AffineOneRowCofactor
public import RKCert.ReviewedNative.Chronological.RationalPivotCofactor
import RKCert.ReviewedNative.Chronological.RationalMinorSelection
import Lean.Elab.Tactic.Omega

public section

/-! # Rank-one profile degree charged by the actual cofactor losses

Keep all independent constant chain rows and the chosen final pivot
in one square solve. Replacing only that pivot row obtains every
final-state cofactor with the same normalizing factor. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial

/-- A primitive polynomial projection of a one-dimensional rational
kernel fits the remaining cofactor allowance. Sampled kernel
nullity loses only one direction, even though intermediate states
are not assumed polynomial. -/
theorem rational_rank_one_profile_cofactor_budget
    {K α β γ ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α β K[X]) (R : Finset α) (S : Finset K)
    (seed : γ ↪ α) (constant : ∀ j, seed j ∉ R)
    (degree : ∀ i j, (A i j).natDegree ≤ if i ∈ R then 1 else 0)
    (onto : Function.Surjective
      ((A.map (algebraMap K[X] (RatFunc K))).submatrix seed id).mulVecLin)
    (f : ι → β) (j : ι) (p u : ι → K[X]) (v : β → RatFunc K)
    (p0 : p j ≠ 0)
    (vker : (A.map (algebraMap K[X] (RatFunc K))).mulVecLin v = 0)
    (line : ∀ w ∈ (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker,
      ∃ a : RatFunc K, w = a • v)
    (profile : ∀ i, v (f i) = algebraMap K[X] (RatFunc K) (p i) /
      algebraMap K[X] (RatFunc K) (p j))
    (bezout : ∑ i, u i*p i = 1) :
    (p j).natDegree +
      (∑ a ∈ S, (finrank K (A.map (evalRingHom a)).mulVecLin.ker-1)) +
      (finrank K (affineLeading A R).mulVecLin.ker-1) + Fintype.card γ + 1 ≤ Fintype.card β := by
  classical
  let τ := algebraMap K[X] (RatFunc K)
  let B (i : ι) : Matrix Unit β K := Matrix.of fun _ => Pi.single (f i) 1
  let P := pencilRowStack A ((B j).map C)
  let seed' : γ ⊕ Unit ↪ α ⊕ Unit := seed.sumMap (Function.Embedding.refl Unit)
  have normalized : v (f j) = 1 := by
    rw [profile,div_self (RatFunc.algebraMap_ne_zero p0)]
  have pivot (i : ι) : (B i).map C = (Matrix.of fun _ => Pi.single (f i) 1 : Matrix Unit β K[X]) := by
    apply Matrix.ext
    intro a k
    let C₀ : K →+* K[X] := Polynomial.C
    change C₀ ((Pi.single (f i) 1 : β → K) k) = (Pi.single (f i) 1 : β → K[X]) k
    by_cases h : k = f i
    · subst k
      simp only [Pi.single_eq_same,map_one]
    · simp only [Pi.single_eq_of_ne h,map_zero]
  have left (w : β → RatFunc K) (i : α) :
      (P.map τ).mulVecLin w (Sum.inl i) = (A.map τ).mulVecLin w i := by
    simp only [P,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,pencilRowStack_inl]
  have right (w : β → RatFunc K) (i : Unit) :
      (P.map τ).mulVecLin w (Sum.inr i) = w (f j) := by
    change (∑ k, τ (P (Sum.inr i) k)*w k) = _
    simp only [P,pencilRowStack_inr,pivot,Matrix.of_apply]
    rw [Finset.sum_eq_single (f j)]
    · rw [Pi.single_eq_same,map_one,one_mul]
    · intro k _ ne
      rw [Pi.single_eq_of_ne ne,map_zero,zero_mul]
    · simp
  have seedOnto : Function.Surjective ((P.map τ).submatrix seed' id).mulVecLin := by
    intro y
    obtain ⟨w,hw⟩ := onto (fun k => y (.inl k))
    let a := y (.inr ()) - w (f j)
    refine ⟨w+a • v,?_⟩
    funext i
    rcases i with i | i
    · change (P.map τ).mulVecLin (w+a • v) (.inl (seed i)) = y (.inl i)
      rw [left,map_add,map_smul,vker,smul_zero,add_zero]
      exact congrFun hw i
    · cases i
      change (P.map τ).mulVecLin (w+a • v) (.inr ()) = y (.inr ())
      rw [right,Pi.add_apply,Pi.smul_apply,normalized,smul_eq_mul,mul_one]
      change w (f j) + (y (.inr ()) - w (f j)) = y (.inr ())
      rw [add_comm,sub_add_cancel]
  have full : Function.Injective (P.map τ).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro w hw
    have h := LinearMap.mem_ker.mp hw
    have aw : w ∈ (A.map τ).mulVecLin.ker := by
      refine LinearMap.mem_ker.mpr (funext fun i => ?_)
      exact (left w i).symm.trans (congrFun h (.inl i))
    obtain ⟨a,rfl⟩ := line w aw
    have a0 : a = 0 := by
      have hz := congrFun h (.inr ())
      rwa [right,Pi.smul_apply,normalized,smul_eq_mul,mul_one] at hz
    rw [Submodule.mem_bot,a0,zero_smul]
  obtain ⟨rows,keep,nonsing⟩ := exists_full_minor_retaining_onto_rows (P.map τ) seed' seedOnto full
  let Q := P.submatrix rows id
  have det0 : Q.det ≠ 0 := by
    intro z
    apply nonsing
    change (τ.mapMatrix Q).det = 0
    rw [← τ.map_det,z,map_zero]
  let r := (keep (.inr ())).choose
  have rowAt : rows r = Sum.inr () := (keep (.inr ())).choose_spec
  have rowPiv : Q r = Pi.single (f j) 1 := by
    funext k
    change P (rows r) k = _
    rw [rowAt]
    simp only [P,pencilRowStack_inr,pivot,Matrix.of_apply]
  have actual : Q.map τ *ᵥ v = Pi.single r 1 := by
    funext k
    change (P.map τ).mulVecLin v (rows k) = _
    cases h : rows k with
    | inl i =>
      have ne : k ≠ r := by
        intro eq
        subst k
        rw [rowAt] at h
        cases h
      rw [Pi.single_eq_of_ne ne,left,vker]
      rfl
    | inr i =>
      cases i
      have eq : k = r := rows.injective (h.trans rowAt.symm)
      clear h
      subst k
      rw [right,normalized,Pi.single_eq_same]
  let factor : K[X] := ∏ a ∈ S, (X-C a)^(finrank K (A.map (evalRingHom a)).mulVecLin.ker-1)
  have fac0 : factor ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a)
  have df : factor.natDegree = ∑ a ∈ S, (finrank K (A.map (evalRingHom a)).mulVecLin.ker-1) := by
    dsimp only [factor]
    rw [natDegree_prod _ _ (fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a))]
    simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  have shared (i : ι) : factor ∣ Q.adjugate (f i) r := by
    rw [Matrix.adjugate_apply]
    have repl : Q.updateRow r (Pi.single (f i) 1) =
        (pencilRowStack A ((B i).map C)).submatrix rows id := by
      apply Matrix.ext
      intro k l
      by_cases e : k = r
      · subst k
        rw [Matrix.updateRow_self,Matrix.submatrix_apply,rowAt,pencilRowStack_inr,pivot]
        rfl
      · rw [Matrix.updateRow_ne e,Matrix.submatrix_apply]
        change P (rows k) l = _
        cases h : rows k with
        | inl k =>
          simp only [P,pencilRowStack_inl,id_eq]
        | inr k =>
          cases k
          exact False.elim (e (rows.injective (h.trans rowAt.symm)))
    rw [repl]
    exact (affine_one_row_augmented_minor_charges A (B i) R S rows degree).1
  obtain ⟨q,hq,divq⟩ :=
    polynomial_pivot_profile_divides_residual_cofactor Q r f j p u v factor fac0 p0
      rowPiv actual profile bezout shared
  have q0 : q ≠ 0 := by
    intro z
    exact det0 (by rw [hq,z,mul_zero])
  have pq := natDegree_le_of_dvd divq q0
  have cap := (affine_one_row_augmented_minor_charges A (B j) R S rows degree).2 det0
  change Q.det.natDegree + _ ≤ (Finset.univ.filter (fun i => rows i ∈ oneRowAugmentedVariables R)).card at cap
  rw [hq,natDegree_mul fac0 q0,df] at cap
  let T := Finset.univ.filter (fun i => rows i ∈ oneRowAugmentedVariables R)
  let probe : γ ⊕ Unit → β := fun k => (keep k).choose
  have hit (k : γ ⊕ Unit) : rows (probe k) = seed' k := (keep k).choose_spec
  have injection : Function.Injective probe := fun a b h =>
    seed'.injective ((hit a).symm.trans ((congrArg rows h).trans (hit b)))
  let W := Finset.univ.map (⟨probe,injection⟩ : (γ ⊕ Unit) ↪ β)
  have disj : Disjoint T W := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    have h : seed' k ∈ oneRowAugmentedVariables R := (hit k) ▸ (Finset.mem_filter.mp hi).2
    rcases k with k | k
    · exact constant k ((oneRowAugmentedVariables_inl R (seed k)).mp h)
    · exact oneRowAugmentedVariables_inr R k h
  have width : T.card + Fintype.card γ + 1 ≤ Fintype.card β := by
    calc
      _ = (T ∪ W).card := by rw [Finset.card_union_of_disjoint disj,Finset.card_map,
        Finset.card_univ,Fintype.card_sum,Fintype.card_unit,add_assoc]
      _ ≤ _ := Finset.card_le_univ _
  change _ ≤ T.card at cap
  omega

end RKResearch.Certified.Graded.Chronological
