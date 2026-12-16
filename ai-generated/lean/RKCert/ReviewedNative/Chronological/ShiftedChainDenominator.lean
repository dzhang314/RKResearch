module

public import RKCert.ReviewedNative.Chronological.RationalKernelDenominator
public import RKCert.ReviewedNative.Chronological.ShiftedChainPencil
import Lean.Elab.Tactic.Omega

public section

/-! # The common denominator of a pivot-normalized guarded chain

The constant shifts, constant guard and final-coordinate pivots
are retained by the same square solve. Only primitive rows
contribute to its denominator degree. -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial Matrix
open scoped Matrix

private theorem constant_polynomial_rows_rational_onto
    {K α β γ : Type*} [Field K] [Fintype β] [Fintype γ]
    (A : Matrix α β K[X]) (seed : γ ↪ α)
    (degree : ∀ i j, (A (seed i) j).natDegree ≤ 0)
    (onto : Function.Surjective ((A.map (evalRingHom (0 : K))).submatrix seed id).mulVecLin) :
    Function.Surjective ((A.map (algebraMap K[X] (RatFunc K))).submatrix seed id).mulVecLin := by
  classical
  let B := (A.map (evalRingHom (0 : K))).submatrix seed id
  let σ := algebraMap K (RatFunc K)
  have cmp : (A.map (algebraMap K[X] (RatFunc K))).submatrix seed id = B.map σ := by
    ext i j
    change algebraMap K[X] (RatFunc K) (A (seed i) j) =
      σ ((A (seed i) j).eval 0)
    rw [eq_C_of_natDegree_le_zero (degree i j), eval_C, C_eq_algebraMap]
    exact (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) _).symm
  have ho : Function.Surjective B.mulVec := onto
  obtain ⟨H,h⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp ho
  have h' : B.map σ * H.map σ = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one σ (map_zero σ) (map_one σ)]
  rw [cmp]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨H.map σ,h'⟩

/-- The final-state projection of a full guarded-chain kernel
basis with a literal pivot minor has a polynomial denominator.
The two original constant row families and the final-coordinate
pivots are all free of degree cost. -/
theorem shiftedChain_final_basis_common_denominator
    {K ι κ η β : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] [Fintype β] [DecidableEq β] {t : ℕ}
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (ontoQ : Function.Surjective Q) (ontoG : Function.Surjective G)
    (V : Matrix (Fin (t+1) × ι) β (RatFunc K)) (pivot : β ↪ ι)
    (identity : V.submatrix (fun j => (Fin.last t, pivot j)) id = 1)
    (basis : LinearMap.range V.mulVecLin =
      ((shiftedChainPencil (t := t) Q T D G).map (algebraMap K[X] (RatFunc K))).mulVecLin.ker) :
    ∃ (d : K[X]) (N : Matrix ι β K[X]), d ≠ 0 ∧
      d.natDegree + (t*Fintype.card κ + Fintype.card η) + Fintype.card β ≤ (t+1)*Fintype.card ι ∧
      (algebraMap K[X] (RatFunc K) d) • V.submatrix (fun j => (Fin.last t,j)) id =
        N.map (algebraMap K[X] (RatFunc K)) := by
  classical
  let A := shiftedChainPencil (t := t) Q T D G
  let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
  let seed : (Fin t × κ ⊕ η) ↪ ChainPencilRow t κ η := ⟨Sum.inr, Sum.inr_injective⟩
  let last : ι ↪ Fin (t+1) × ι :=
    ⟨fun i => (Fin.last t,i), fun _ _ eq => congrArg Prod.snd eq⟩
  have const (i : Fin t × κ ⊕ η) : seed i ∉ R := by
    intro h
    obtain ⟨_,_,eq⟩ := Finset.mem_map.mp h
    cases eq
  have degree (i j) : (A i j).natDegree ≤ if i ∈ R then 1 else 0 :=
    shiftedChainPencil_affine Q T D G i j
  have dc (i : Fin t × κ ⊕ η) (j : Fin (t+1) × ι) : (A (seed i) j).natDegree ≤ 0 := by
    simpa only [const i, ite_false] using degree (seed i) j
  have onto := constant_polynomial_rows_rational_onto A seed dc
    (shiftedChainPencil_constant_onto (t := t) Q T D G 0 ontoQ ontoG)
  obtain ⟨d,N,nz,bound,clear⟩ :=
    rational_kernel_basis_pivot_denominator A V R seed const degree onto (pivot.trans last) identity basis
  have lastClear := congrArg (fun M => M.submatrix last id) clear
  exact ⟨d,N.submatrix last id,nz,
    by simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using bound,lastClear⟩

/-- If the chain uses at most g shifts and its quotient drops g
coordinates, the first-deficient degree bound on every nonzero
constant combination of terminal rows is minus (ℓ+g²−1).
The exact guarded-kernel basis and its final pivots remain explicit
hypotheses. -/
theorem shiftedChain_final_basis_intDegree_lower
    {K ι κ η β : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] [Fintype β] [DecidableEq β] {t g : ℕ}
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (ontoQ : Function.Surjective Q) (ontoG : Function.Surjective G)
    (V : Matrix (Fin (t+1) × ι) β (RatFunc K)) (pivot : β ↪ ι)
    (identity : V.submatrix (fun j => (Fin.last t, pivot j)) id = 1)
    (basis : LinearMap.range V.mulVecLin =
      ((shiftedChainPencil (t := t) Q T D G).map (algebraMap K[X] (RatFunc K))).mulVecLin.ker)
    (width : Fintype.card κ + g = Fintype.card ι) (steps : t ≤ g) (positive : 0 < Fintype.card β)
    (u : ι → K) (j : β)
    (nz : ((algebraMap K (RatFunc K) ∘ u) ᵥ*
      (V.submatrix (fun k => (Fin.last t,k)) id)) j ≠ 0) :
    -(↑(Fintype.card ι + g*g - 1) : ℤ) ≤
      (((algebraMap K (RatFunc K) ∘ u) ᵥ* (V.submatrix (fun k => (Fin.last t,k)) id)) j).intDegree := by
  obtain ⟨d,N,hd,budget,clear⟩ :=
    shiftedChain_final_basis_common_denominator Q T D G ontoQ ontoG V pivot identity basis
  have mulWidth : t*Fintype.card κ + t*g = t*Fintype.card ι := by
    rw [← Nat.mul_add, width]
  have limit : t*g ≤ g*g := Nat.mul_le_mul_right g steps
  rw [Nat.add_mul, one_mul] at budget
  have bound : d.natDegree ≤ Fintype.card ι + g*g - 1 := by omega
  exact (neg_le_neg (Int.ofNat_le.mpr bound)).trans
    (common_denominator_intDegree_lower d hd _ N clear u j nz)

end RKResearch.Certified.Graded.Chronological
