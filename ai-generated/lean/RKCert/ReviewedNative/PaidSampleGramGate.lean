module

public import RKCert.ReviewedNative.PaidHullMoments
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The mixed sample determinant over paid fields

Coinciding zero labels are used only to show the formal polynomial
is nonzero. The eventual actual selected clocks must still be distinct.
-/

namespace RKResearch.Certified.ParametricNodalMoments

open Polynomial
open scoped Matrix Polynomial

variable {σ K : Type*} [DecidableEq σ] [Field K] {r : ℕ}

/-- Gram matrix of the unknown quotient after its sampled roots
are removed. -/
noncomputable def sampleGram (free : Finset σ) (x : σ → K) (r : ℕ) :
    Matrix (Fin (r+1)) (Fin (r+1)) K :=
  fun i j => inverseIndexMass (X^(i.val+j.val) * Lagrange.nodal free x)

noncomputable def sampleGramPoly (free : Finset σ) (r : ℕ) :
    Matrix (Fin (r+1)) (Fin (r+1)) (MvPolynomial σ K) :=
  fun i j => hullMoment inverseIndexMass (X^(i.val+j.val)) free

/-- The actual determinant gate of the mixed quotient moment solve. -/
noncomputable def sampleGramGate (free : Finset σ) (r : ℕ) : MvPolynomial σ K :=
  (sampleGramPoly free r).det

theorem sampleGramGate_eval (free : Finset σ) (x : σ → K) (r : ℕ) :
    MvPolynomial.eval x (sampleGramGate free r) = (sampleGram free x r).det := by
  rw [sampleGramGate, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact hullMoment_eval inverseIndexMass _ free x

theorem sampleGram_unit_at_gate (free : Finset σ) (x : σ → K) (r : ℕ)
    (paid : MvPolynomial.eval x (sampleGramGate free r) ≠ 0) :
    IsUnit (sampleGram free x r).det := by
  rw [sampleGramGate_eval] at paid
  exact isUnit_iff_ne_zero.mpr paid

/-- Evaluating every free label at zero turns the symbolic sample
Gram matrix into an invertible shifted Hilbert matrix. This pays
nonvanishing in any field where the last denominator h+2r+1 is
paid, with h the number of sampled labels. -/
theorem sampleGramGate_ne_zero (free : Finset σ) (r : ℕ) {p : ℕ}
    (width : free.card+2*r+1≤p) (pay : (p.factorial : K) ≠ 0) :
    (sampleGramGate free r : MvPolynomial σ K) ≠ 0 := by
  let x : σ → K := fun _ => 0
  let H := sampleGram free x r
  have reads (i j : Fin (r+1)) : H i j = 1 / ((i.val+j.val+(free.card+1) : ℕ) : K) := by
    simp only [H,sampleGram, Lagrange.nodal_eq, x, Polynomial.C_0, sub_zero, Finset.prod_const,
      ← pow_add, inverseIndexMass_X_pow, add_assoc]
  have hinj : Function.Injective H.mulVec := (injective_iff_map_eq_zero H.mulVecLin).mpr <| by
    intro v rows
    apply paid_shiftedHilbert_kernel (free.card+1) (by omega) (m:=p) (by omega)
      (fun _ pos small => natCast_ne_zero_of_paid_factorial pay pos small)
    intro i
    have h : (∑ j : Fin (r+1), H i j*v j) = 0 := congrFun rows i
    simpa only [reads, one_div, div_eq_mul_inv, one_mul, mul_comm] using h
  have hdet : H.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det H).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  intro dead
  exact hdet (by rw [show H.det = MvPolynomial.eval x (sampleGramGate free r) from
    (sampleGramGate_eval free x r).symm, dead, map_zero])

omit [DecidableEq σ] in
private theorem degreeOf_finset_sum_le {τ : Type*} (s : Finset τ) (p : τ → MvPolynomial σ K)
    (i : σ) (d : ℕ) (bound : ∀ j ∈ s, (p j).degreeOf i ≤ d) :
    (∑ j ∈ s, p j).degreeOf i ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s no old =>
    rw [Finset.sum_insert no]
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans
      (max_le (bound j (Finset.mem_insert_self _ _)) (old (fun _ hi => bound _ (Finset.mem_insert_of_mem hi))))

/-- Each sampled coordinate costs at most r+1 in the determinant;
a label outside this bank costs zero. -/
theorem sampleGramGate_degree_charge (free : Finset σ) (r : ℕ) (i : σ) :
    (sampleGramGate (K:=K) free r).degreeOf i ≤ if i∈free then r+1 else 0 := by
  classical
  let M := sampleGramPoly (K:=K) free r
  let cap := if i∈free then r+1 else 0
  have product (π : Equiv.Perm (Fin (r+1))) :
      (∏ j : Fin (r+1), M j (π j)).degreeOf i ≤ cap := by
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (r+1), if i∈free then 1 else 0 := Finset.sum_le_sum
        (fun j _ => hullMoment_degree_charge inverseIndexMass _ free i)
      _ = _ := by by_cases h : i∈free <;> simp [cap,h]
  change M.det.degreeOf i ≤ cap
  rw [Matrix.det_eq_detp_sub_detp]
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · apply degreeOf_finset_sum_le
    intro π _
    exact product π
  · apply degreeOf_finset_sum_le
    intro π _
    exact product π

end RKResearch.Certified.ParametricNodalMoments
