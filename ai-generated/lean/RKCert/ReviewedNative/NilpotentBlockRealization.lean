module

public import RKResearch.OrderConditions
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.NilpotentBlock

open FiniteRootedTree
open scoped Matrix BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R]

private def predecessor {r : ℕ} (k : Fin (r+1)) : Fin (r+1) :=
  ⟨k.val-1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩

/-- Each old row reads completed earlier blocks, and each copy cancels its
own common diagonal input with its immediate block predecessor. -/
noncomputable def stages (A : Matrix ι ι R) (γ : R) (r : ℕ) :
    Matrix (ι × Fin (r+1)) (ι × Fin (r+1)) R := by
  classical
  exact fun x y =>
    (if y.2 = Fin.last r then A x.1 y.1 else 0) +
    (if y = x then γ else 0) -
    (if x.2 = 0 then 0 else if y = (x.1, predecessor x.2) then γ else 0)

/-- Only completed blocks contribute to the output. -/
def weights (b : ι → R) (r : ℕ) : ι × Fin (r+1) → R :=
  fun x => if x.2 = Fin.last r then b x.1 else 0

private theorem mulVec_stages (A : Matrix ι ι R) (γ : R) (r : ℕ)
    (v : ι × Fin (r+1) → R) (i : ι) (k : Fin (r+1)) :
    (stages A γ r *ᵥ v) (i,k) =
      (A *ᵥ fun j => v (j,Fin.last r)) i +
        γ * (v (i,k) - if k = 0 then 0 else v (i,predecessor k)) := by
  classical
  have ext :
      (∑ j : ι × Fin (r+1), (if j.2 = Fin.last r then A i j.1 else 0) * v j) =
        (A *ᵥ fun j => v (j,Fin.last r)) i := by
    rw [Fintype.sum_prod_type]
    simp [ite_mul, Matrix.mulVec, dotProduct]
  have diag :
      (∑ j : ι × Fin (r+1), (if j = (i,k) then γ else 0) * v j) = γ * v (i,k) := by
    simp [ite_mul]
  simp only [stages, Matrix.mulVec, dotProduct, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [ext, diag]
  by_cases hk : k = 0 <;> simp [hk, ite_mul, mul_sub, add_sub_assoc, Matrix.mulVec, dotProduct]


private theorem mulVec_stage_difference
    (A : Matrix ι ι R) (γ : R) (r : ℕ) (hγ : γ^(r+1) = 0)
    (u : FiniteRootedTree)
    (hu : ∀ i k, γ^(k.val+1) ∣ Φ u (stages A γ r) (i,k) - Φ u A i)
    (i : ι) (k : Fin (r+1)) :
    γ^(k.val+1) ∣
      (stages A γ r *ᵥ Φ u (stages A γ r)) (i,k) - (A *ᵥ Φ u A) i := by
  have read : (fun j => Φ u (stages A γ r) (j, Fin.last r)) = Φ u A := by
    funext j
    have hj := hu j (Fin.last r)
    rw [Fin.val_last, hγ, zero_dvd_iff] at hj
    exact sub_eq_zero.mp hj
  rw [mulVec_stages, read, add_sub_cancel_left]
  by_cases hk : k = 0
  · simp [hk]
  · have hp : (predecessor k).val + 1 = k.val := by
      have hk' : k.val ≠ 0 := fun hz => hk (Fin.ext hz)
      change k.val - 1 + 1 = k.val
      omega
    have hprev := hu i (predecessor k)
    rw [hp] at hprev
    have hcur := (pow_dvd_pow γ (Nat.le_succ k.val)).trans (hu i k)
    have hd := dvd_sub hcur hprev
    rw [sub_sub_sub_cancel_right] at hd
    simpa [hk, pow_succ, mul_comm (γ ^ k.val) γ] using
      mul_dvd_mul_left γ hd

/-- The kth copy agrees with the explicit source modulo the (k+1)st
power of the prescribed diagonal. The final copy therefore agrees exactly. -/
theorem stage_difference_dvd
    (A : Matrix ι ι R) (γ : R) (r : ℕ) (hγ : γ^(r+1) = 0)
    (t : FiniteRootedTree) (i : ι) (k : Fin (r+1)) :
    γ^(k.val+1) ∣ Φ t (stages A γ r) (i,k) - Φ t A i := by
  revert i k
  induction t with
  | leaf => intro i k; simp
  | butcherProduct t u ht hu =>
    intro i k
    change γ^(k.val+1) ∣
      Φ t (stages A γ r) (i,k) * (stages A γ r *ᵥ Φ u (stages A γ r)) (i,k) -
        Φ t A i * (A *ᵥ Φ u A) i
    rw [show ∀ a b c d : R, a * b - c * d = (a-c)*b + c*(b-d) by intros; ring]
    exact dvd_add (dvd_mul_of_dvd_left (ht i k) _)
      (dvd_mul_of_dvd_right (mulVec_stage_difference A γ r hγ u hu i k) _)

theorem completed_stage
    (A : Matrix ι ι R) (γ : R) (r : ℕ) (hγ : γ^(r+1) = 0)
    (t : FiniteRootedTree) (i : ι) :
    Φ t (stages A γ r) (i,Fin.last r) = Φ t A i := by
  have h := stage_difference_dvd A γ r hγ t i (Fin.last r)
  rw [Fin.val_last, hγ, zero_dvd_iff] at h
  exact sub_eq_zero.mp h

/-- Every rooted output weight is exactly preserved, without any
factorial-invertibility requirement. -/
theorem weighted_stage
    (A : Matrix ι ι R) (b : ι → R) (γ : R) (r : ℕ) (hγ : γ^(r+1) = 0)
    (t : FiniteRootedTree) :
    weights b r ⬝ᵥ Φ t (stages A γ r) = b ⬝ᵥ Φ t A := by
  classical
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]
  simp [weights, ite_mul, completed_stage A γ r hγ]



private theorem reindex_Φ {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (M : Matrix I I R) (t : FiniteRootedTree) :
    Φ t (Matrix.reindex e e M) = Φ t M ∘ e.symm := by
  induction t with
  | leaf => rfl
  | butcherProduct u v ihu ihv =>
    rw [Φ, ihu, ihv]
    have m : (Matrix.reindex e e M) *ᵥ (Φ v M ∘ e.symm) = (M *ᵥ Φ v M) ∘ e.symm := by
      change M.submatrix e.symm e.symm *ᵥ (Φ v M ∘ e.symm) = _
      rw [Matrix.submatrix_mulVec_equiv]
      congr 2
      funext i
      simp
    rw [m]
    rfl

/-- Physical stage indices list each source block consecutively. -/
noncomputable def chronologicalStages {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (γ : R) (r : ℕ) :
    Matrix (Fin (s*(r+1))) (Fin (s*(r+1))) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (stages A γ r)

def chronologicalWeights {s : ℕ} (b : Fin s → R) (r : ℕ) : Fin (s*(r+1)) → R :=
  weights b r ∘ finProdFinEquiv.symm

private theorem chronological_lt {s r : ℕ}
    {i j : Fin s} {k l : Fin (r+1)}
    (h : finProdFinEquiv (i,k) < finProdFinEquiv (j,l)) :
    i < j ∨ i = j ∧ k < l := by
  change k.val + (r+1)*i.val < l.val + (r+1)*j.val at h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Or.inl hlt
  · exact Or.inr ⟨rfl, Nat.lt_of_add_lt_add_right h⟩
  · have hji : j.val + 1 ≤ i.val := hgt
    have hbound : l.val + (r+1)*j.val < (r+1)*i.val := calc
      _ < (r+1) + (r+1)*j.val := Nat.add_lt_add_right l.isLt _
      _ = (r+1)*(j.val+1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hji
    omega

theorem chronological_lowerTriangular {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (γ : R) (r : ℕ)
    (hA : ∀ i j, i ≤ j → A i j = 0) :
    (chronologicalStages A γ r).IsLowerTriangular := by
  classical
  intro x y h
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective y
  simp only [chronologicalStages, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases chronological_lt h with hij | ⟨rfl,hkl⟩
  · simp [stages, hA i j hij.le, hij.ne.symm]
  · have hpred : predecessor k ≤ k := Nat.sub_le _ _
    simp [stages, hA i i le_rfl, hkl.ne.symm, (hpred.trans_lt hkl).ne.symm]

theorem chronological_diagonal {s : ℕ} (A : Matrix (Fin s) (Fin s) R)
    (γ : R) (r : ℕ) (hA : ∀ i, A i i = 0) (x : Fin (s*(r+1))) :
    chronologicalStages A γ r x x = γ := by
  classical
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective x
  simp only [chronologicalStages, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  by_cases hk : k = 0
  · simp [stages, hA, hk]
  · have hprev : k ≠ predecessor k := by
      intro e
      have he := congrArg Fin.val e
      have hk' : k.val ≠ 0 := fun hz => hk (Fin.ext hz)
      change k.val = k.val - 1 at he
      omega
    simp [stages, hA, hk, hprev]

theorem chronological_weighted_stage {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (b : Fin s → R) (γ : R) (r : ℕ) (hγ : γ^(r+1) = 0)
    (t : FiniteRootedTree) :
    chronologicalWeights b r ⬝ᵥ Φ t (chronologicalStages A γ r) = b ⬝ᵥ Φ t A := by
  unfold chronologicalStages chronologicalWeights
  rw [reindex_Φ]
  change (∑ i, (fun x => weights b r x * Φ t (stages A γ r) x) (finProdFinEquiv.symm i)) = _
  exact (finProdFinEquiv.symm.sum_comp
    (fun x : Fin s × Fin (r+1) => weights b r x * Φ t (stages A γ r) x)).trans
      (weighted_stage A b γ r hγ t)

/-- All ordinary orders, and hence their failures, are preserved. -/
theorem chronological_hasOrder_iff {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (b : Fin s → R) (γ : R) (r p : ℕ) (hγ : γ^(r+1) = 0) :
    HasOrder p (chronologicalStages A γ r) (chronologicalWeights b r) ↔ HasOrder p A b := by
  simp only [HasOrder, chronological_weighted_stage A b γ r hγ]

/-- An explicit source admits a physical lower-triangular realization of
s times (r+1) stages at a prescribed γ with γ^(r+1) = 0.
The realization preserves all rooted outputs, hence also exact ordinary order. -/
theorem prescribed_nilpotent_realization {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (b : Fin s → R) (γ : R) (r : ℕ)
    (hA : ∀ i j, i ≤ j → A i j = 0) (hγ : γ^(r+1) = 0) :
    ∃ (B : Matrix (Fin (s*(r+1))) (Fin (s*(r+1))) R) (w : Fin (s*(r+1)) → R),
      B.IsLowerTriangular ∧ (∀ i, B i i = γ) ∧
        ∀ t : FiniteRootedTree, w ⬝ᵥ Φ t B = b ⬝ᵥ Φ t A :=
  ⟨chronologicalStages A γ r, chronologicalWeights b r,
    chronological_lowerTriangular A γ r hA,
    chronological_diagonal A γ r (fun i => hA i i le_rfl),
    chronological_weighted_stage A b γ r hγ⟩

end RKResearch.Certified.NilpotentBlock
