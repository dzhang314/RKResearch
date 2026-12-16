module

public import RKCert.ReviewedNative.Chronological.RationalMinorDenominator
import RKCert.ReviewedNative.Chronological.RationalPencilRead
import Lean.Elab.Tactic.Omega

public section

/-! # A literal coordinate gauge supplies a polynomial kernel denominator

Independent constant constraint rows remain in the square solve.
Appending the identity pivot reads costs no polynomial degree. -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial Matrix

variable {K α β γ δ : Type*} [Field K]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α]
  [DecidableEq β] [DecidableEq δ]

/-- A rational kernel basis with a literal identity row minor
admits a shared polynomial denominator. Retaining the given
constant rows and adding the pivot equations consumes no degree. -/
theorem rational_kernel_basis_pivot_denominator
    (A : Matrix α β K[X]) (V : Matrix β δ (RatFunc K))
    (vary : Finset α) (seed : γ ↪ α) (constant : ∀ j, seed j ∉ vary)
    (degree : ∀ i j, (A i j).natDegree ≤ if i ∈ vary then 1 else 0)
    (onto : Function.Surjective
      ((A.map (algebraMap K[X] (RatFunc K))).submatrix seed id).mulVecLin)
    (pivot : δ ↪ β) (identity : V.submatrix pivot id = 1)
    (basis : LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker) :
    ∃ (d : K[X]) (N : Matrix β δ K[X]), d ≠ 0 ∧
      d.natDegree + Fintype.card γ + Fintype.card δ ≤ Fintype.card β ∧
      (algebraMap K[X] (RatFunc K) d) • V = N.map (algebraMap K[X] (RatFunc K)) := by
  classical
  let F := RatFunc K
  let τ := algebraMap K[X] F
  let A₀ := A.map τ
  let Q := (1 : Matrix β β K[X]).submatrix pivot id
  let P := pencilRowStack A Q
  let B := pencilRowStack (0 : Matrix α δ K[X]) (1 : Matrix δ δ K[X])
  let C : (β → F) →ₗ[F] (δ → F) := LinearMap.funLeft F F pivot
  let R : Finset (α ⊕ δ) := vary.map ⟨Sum.inl, Sum.inl_injective⟩
  let seed' : (γ ⊕ δ) ↪ (α ⊕ δ) := seed.sumMap (Function.Embedding.refl δ)
  have kill (x : δ → F) : A₀.mulVecLin (V.mulVecLin x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← basis]
    exact LinearMap.mem_range_self _ _
  have observe (x : δ → F) : C (V.mulVecLin x) = x := by
    change (V.submatrix pivot id).mulVecLin x = x
    rw [identity, Matrix.mulVecLin_apply, Matrix.one_mulVec]
  have mapQ : Q.map τ = (1 : Matrix β β F).submatrix pivot id := by
    change ((1 : Matrix β β K[X]).map τ).submatrix pivot id = _
    rw [Matrix.map_one τ (map_zero τ) (map_one τ)]
  have pick (x : β → F) : (Q.map τ).mulVecLin x = C x := by
    rw [mapQ]
    funext i
    change (1 : Matrix β β F).mulVec x (pivot i) = x (pivot i)
    rw [Matrix.one_mulVec]
  have read₁ (x : β → F) (i : α) :
      (P.map τ).mulVecLin x (Sum.inl i) = A₀.mulVecLin x i := by
    simp only [P, A₀, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, pencilRowStack_inl]
  have read₂ (x : β → F) (i : δ) :
      (P.map τ).mulVecLin x (Sum.inr i) = C x i := by
    rw [← pick x]
    simp only [P, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, pencilRowStack_inr]
  have seedOnto : Function.Surjective ((P.map τ).submatrix seed' id).mulVecLin := by
    intro y
    let Aseed := (A₀.submatrix seed id).mulVecLin
    obtain ⟨v,hv⟩ := onto (fun i => y (.inl i))
    let x := (fun j => y (.inr j)) - C v
    let w := V.mulVecLin x
    have hw : Aseed w = 0 := funext fun i => congrFun (kill x) (seed i)
    refine ⟨v+w, ?_⟩
    funext i
    rcases i with k | k
    · change (P.map τ).mulVecLin (v+w) (.inl (seed k)) = _
      rw [read₁]
      change Aseed (v+w) k = _
      rw [map_add, hw, add_zero, hv]
    · change (P.map τ).mulVecLin (v+w) (.inr k) = _
      rw [read₂,map_add]
      change (C v + C (V.mulVecLin x)) k = _
      rw [observe]
      change (C v + ((fun j => y (.inr j)) - C v)) k = _
      rw [add_comm (C v), sub_add_cancel]
  have full : Function.Injective (P.map τ).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    have e := LinearMap.mem_ker.mp hv
    have inK : v ∈ A₀.mulVecLin.ker := by
      apply LinearMap.mem_ker.mpr
      funext i
      exact (read₁ v i).symm.trans (congrFun e (.inl i))
    rw [← basis] at inK
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp inK
    have zero : C (V.mulVecLin x) = 0 := by
      funext i
      exact (read₂ _ i).symm.trans (congrFun e (.inr i))
    rw [observe] at zero
    rw [Submodule.mem_bot, zero, map_zero]
  have killMat : A₀ * V = 0 := by
    apply Matrix.toLin'.injective
    change (A₀*V).mulVecLin = (0 : Matrix α δ F).mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_zero]
    exact LinearMap.ext kill
  have pickMat : Q.map τ * V = 1 := by
    rw [mapQ]
    change ((1 : Matrix β β F) * V).submatrix pivot id = _
    rw [Matrix.one_mul, identity]
  have solved : P.map τ * V = B.map τ := by
    ext i j
    rcases i with i | i
    · simp only [P, B, Matrix.mul_apply, Matrix.map_apply, pencilRowStack_inl,
        Matrix.zero_apply, map_zero]
      exact congrArg (fun M => M i j) killMat
    · have right : τ ((1 : Matrix δ δ K[X]) i j) = (1 : Matrix δ δ F) i j :=
        congrArg (fun M => M i j) (Matrix.map_one τ (map_zero τ) (map_one τ))
      simp only [P, B, Matrix.mul_apply, Matrix.map_apply, pencilRowStack_inr]
      exact (congrArg (fun M => M i j) pickMat).trans right.symm
  have ctrl (i j) : (P i j).natDegree ≤ if i ∈ R then 1 else 0 := by
    rcases i with i | i
    · have mem : Sum.inl i ∈ R ↔ i ∈ vary := by
        constructor
        · intro h
          obtain ⟨k,hk,eq⟩ := Finset.mem_map.mp h
          exact (Sum.inl.inj eq) ▸ hk
        · intro h
          exact Finset.mem_map.mpr ⟨i,h,rfl⟩
      simpa only [P, pencilRowStack_inl, mem] using degree i j
    · have no : Sum.inr i ∉ R := by
        rintro h
        obtain ⟨_,_,e⟩ := Finset.mem_map.mp h
        cases e
      simp only [P, pencilRowStack_inr, no, ite_false, Q, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply]
      split <;> simp
  have hc (j : γ ⊕ δ) : seed' j ∉ R := by
    intro mem
    obtain ⟨i, hi, eq⟩ := Finset.mem_map.mp mem
    cases j with
    | inl j =>
      have e : i = seed j := Sum.inl.inj eq
      exact constant j (e ▸ hi)
    | inr j => cases eq
  obtain ⟨d,N,hd,budget,clear⟩ :=
    rational_polynomial_solve_common_denominator P B V R seed' hc ctrl seedOnto full solved
  rw [Fintype.card_sum, ← add_assoc] at budget
  exact ⟨d,N,hd,budget,clear⟩

end RKResearch.Certified.Graded.Chronological
