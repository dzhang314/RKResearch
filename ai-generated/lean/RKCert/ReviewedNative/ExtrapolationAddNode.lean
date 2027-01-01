module
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.ExtrapolationAddNode
variable {I R : Type*} [Fintype I] [CommRing R]

def nodes (x : I→R) (z : R) : Option I→R
  | none => z
  | some i => x i

def weights (v : I→R) : Option I→R
  | none => 1-∑ i,v i
  | some i => v i

def moment (x w : I→R) (k : ℕ) : R := ∑ i,w i*x i^k

theorem zero_moment (x v : I→R) (z : R) : moment (nodes x z) (weights v) 0=1 := by
  simp [moment,Fintype.sum_option,nodes,weights]

/-- Appending one node is governed by the simple first-order moment
recurrence. This is valid without an integral-domain hypothesis. -/
theorem moment_succ (x w v : I→R) (z : R)
    (hv : ∀ i,v i*(x i-z) = -z*w i) (k : ℕ) :
    moment (nodes x z) (weights v) (k+1) =
      z*moment (nodes x z) (weights v) k-z*moment x w k := by
  simp only [moment,Fintype.sum_option,nodes,weights,pow_succ]
  simp_rw [Finset.mul_sum]
  have he : (∑ i,v i*(x i^k*x i)) =
      (∑ i,z*(v i*x i^k)) - ∑ i,z*(w i*x i^k) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := hv i
    calc
      _ = (v i*(x i-z))*x i^k+z*(v i*x i^k) := by ring
      _ = _ := by rw [h]; ring
  rw [he]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem exact_of_exact (x w v : I→R) (z : R) (m : ℕ)
    (hv : ∀ i,v i*(x i-z) = -z*w i)
    (hw : ∀ k<m,moment x w k=if k=0 then 1 else 0) :
    ∀ k<m+1,moment (nodes x z) (weights v) k=if k=0 then 1 else 0 := by
  intro k
  induction k with
  | zero => intro _; simpa using zero_moment x v z
  | succ k ih =>
    intro hk
    have hkm : k<m := by omega
    rw [moment_succ x w v z hv k,ih (by omega),hw k hkm]
    by_cases h : k=0 <;> simp [h]

section Field
variable {K : Type*} [Field K]
def adjusted (x w : I→K) (z : K) : I→K := fun i=> -z*w i/(x i-z)

theorem add_node (x w : I→K) (z : K) (m : ℕ)
    (hz : ∀ i,x i≠z)
    (hw : ∀ k<m,moment x w k=if k=0 then 1 else 0) :
    ∀ k<m+1,moment (nodes x z) (weights (adjusted x w z)) k=if k=0 then 1 else 0 := by
  apply exact_of_exact x w _ z m _ hw
  intro i
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (hz i))
end Field

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem norm_bound (v : I→K) :
    (∑ i : Option I, |weights v i|) ≤ 1+2*∑ i,|v i| := by
  rw [Fintype.sum_option]
  simp only [weights]
  have h : |1-∑ i,v i| ≤ 1+∑ i,|v i| := by
    calc
      _ ≤ |(1:K)|+|∑ i,v i| := abs_sub _ _
      _ ≤ _ := by rw [abs_one]; exact add_le_add (le_refl (1:K)) (Finset.abs_sum_le_sum_abs (fun i : I=>v i) Finset.univ)
  calc
    _ ≤ (1+∑ i,|v i|)+∑ i,|v i| := add_le_add h (le_refl _)
    _ = _ := by ring

/-- The cost of a new node closer to zero is bounded by a weighted
sum of ratios of its magnitude to its nodal separations. -/
theorem adjusted_norm_bound (x w : I→K) (z : K) :
    (∑ i : Option I, |weights (adjusted x w z) i|) ≤
      1+2*∑ i,|w i| * (|z| / |x i-z|) := by
  apply (norm_bound (adjusted x w z)).trans
  apply add_le_add (le_refl (1:K))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  simp [adjusted,abs_div,abs_mul,div_eq_mul_inv]
  ring_nf
  exact le_rfl
end Ordered

end RKResearch.Certified.ExtrapolationAddNode
