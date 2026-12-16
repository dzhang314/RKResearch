module

public import RKCert.ReviewedNative.Chronological.RationalMinorSelection
public import RKCert.ReviewedNative.Chronological.SampledMinor
public import Mathlib.FieldTheory.RatFunc.Degree
import Lean.Elab.Tactic.Omega

public section

/-! # A common denominator charged only to variable constraint rows

A full rectangular polynomial solve may retain all independent
constant constraints when selecting its square minor. The
adjugate supplies one denominator for all solution columns. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial

variable {K α β γ δ : Type*} [Field K]

private theorem square_polynomial_solve_clear [Fintype β] [DecidableEq β]
    (A : Matrix β β K[X]) (B : Matrix β δ K[X]) (V : Matrix β δ (RatFunc K))
    (solve : (A.map (algebraMap K[X] (RatFunc K))) * V = B.map (algebraMap K[X] (RatFunc K))) :
    algebraMap K[X] (RatFunc K) A.det • V =
      (A.adjugate * B).map (algebraMap K[X] (RatFunc K)) := by
  let τ := algebraMap K[X] (RatFunc K)
  have adj : A.adjugate.map τ * A.map τ = τ A.det • (1 : Matrix β β (RatFunc K)) := by
    rw [← Matrix.map_mul, Matrix.adjugate_mul, Matrix.map_smul' τ _ _ (map_mul τ),
      Matrix.map_one τ (map_zero τ) (map_one τ)]
  calc
    _ = (A.adjugate.map τ * A.map τ) * V := by rw [adj, Matrix.smul_mul, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, solve, ← Matrix.map_mul]

/-- A polynomial solve with full columns and an independent seed
of constant rows has a common polynomial denominator. Its degree
plus the number of retained free rows is at most the column count. -/
theorem rational_polynomial_solve_common_denominator
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β K[X]) (B : Matrix α δ K[X]) (V : Matrix β δ (RatFunc K))
    (vary : Finset α) (seed : γ ↪ α) (constant : ∀ j, seed j ∉ vary)
    (degree : ∀ i j, (A i j).natDegree ≤ if i ∈ vary then 1 else 0)
    (onto : Function.Surjective
      ((A.map (algebraMap K[X] (RatFunc K))).submatrix seed id).mulVecLin)
    (full : Function.Injective (A.map (algebraMap K[X] (RatFunc K))).mulVecLin)
    (solve : (A.map (algebraMap K[X] (RatFunc K))) * V = B.map (algebraMap K[X] (RatFunc K))) :
    ∃ (d : K[X]) (N : Matrix β δ K[X]), d ≠ 0 ∧
      d.natDegree + Fintype.card γ ≤ Fintype.card β ∧
      (algebraMap K[X] (RatFunc K) d) • V = N.map (algebraMap K[X] (RatFunc K)) := by
  classical
  let τ := algebraMap K[X] (RatFunc K)
  obtain ⟨rows,keep,nz⟩ := exists_full_minor_retaining_onto_rows (A.map τ) seed onto full
  let P := A.submatrix rows id
  let rhs := B.submatrix rows id
  have nonzero : P.det ≠ 0 := by
    intro z
    apply nz
    change ((τ.mapMatrix) P).det = 0
    rw [← τ.map_det, z, map_zero]
  have subs : P.map τ * V = rhs.map τ := by
    ext i j
    exact congrArg (fun M => M (rows i) j) solve
  let R := Finset.univ.filter (fun i => rows i ∈ vary)
  have dP (i j) : (P i j).natDegree ≤ if i ∈ R then 1 else 0 := by
    simpa only [P, Matrix.submatrix_apply, id_eq, R, Finset.mem_filter, Finset.mem_univ, true_and]
      using degree (rows i) j
  have budget : P.det.natDegree ≤ R.card :=
    (Nat.le_add_right _ _).trans (affine_minor_degree_loss P R dP nonzero)
  let k : γ → β := fun j => (keep j).choose
  have hit (j : γ) : rows (k j) = seed j := (keep j).choose_spec
  have injk : Function.Injective k := by
    intro x y h
    apply seed.injective
    rw [← hit, ← hit, h]
  let S : Finset β := Finset.univ.map ⟨k,injk⟩
  have no : Disjoint R S := by
    apply Finset.disjoint_left.mpr
    intro i ri si
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp si
    have h : rows (k j) ∈ vary := (Finset.mem_filter.mp ri).2
    exact constant j (hit j ▸ h)
  have count : R.card + Fintype.card γ ≤ Fintype.card β := by
    rw [← show S.card = Fintype.card γ by simp [S], ← Finset.card_union_of_disjoint no]
    exact Finset.card_le_univ _
  exact ⟨P.det, P.adjugate * rhs, nonzero, (Nat.add_le_add_right budget _).trans count,
    square_polynomial_solve_clear P rhs V subs⟩

/-- Every nonzero constant row combination of a matrix has growth
degree at least minus the degree of a common polynomial denominator. -/
theorem common_denominator_intDegree_lower [Fintype β]
    (d : K[X]) (d0 : d ≠ 0) (V : Matrix β δ (RatFunc K)) (N : Matrix β δ K[X])
    (clear : algebraMap K[X] (RatFunc K) d • V = N.map (algebraMap K[X] (RatFunc K)))
    (u : β → K) (j : δ)
    (nz : ((algebraMap K (RatFunc K) ∘ u) ᵥ* V) j ≠ 0) :
    -(d.natDegree : ℤ) ≤ (((algebraMap K (RatFunc K) ∘ u) ᵥ* V) j).intDegree := by
  let τ := algebraMap K[X] (RatFunc K)
  let v := algebraMap K (RatFunc K) ∘ u
  let p := ((Polynomial.C ∘ u) ᵥ* N) j
  have rename : τ ∘ (Polynomial.C ∘ u) = v := by
    funext i
    exact (RatFunc.algebraMap_C (u i)).trans (DFunLike.congr_fun RatFunc.algebraMap_eq_C (u i)).symm
  have m : τ p = (v ᵥ* N.map τ) j := by
    change τ (((Polynomial.C ∘ u) ᵥ* N) j) = _
    rw [RingHom.map_vecMul, rename]
  have eq := congrArg (fun M => (v ᵥ* M) j) clear
  have e : τ d * (v ᵥ* V) j = τ p := by
    rw [m]
    simpa only [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul] using eq
  have deg := congrArg RatFunc.intDegree e
  rw [RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero d0) nz,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at deg
  change (d.natDegree : ℤ) + ((v ᵥ* V) j).intDegree = (p.natDegree : ℤ) at deg
  change -(d.natDegree : ℤ) ≤ ((v ᵥ* V) j).intDegree
  omega

end RKResearch.Certified.Graded.Chronological
