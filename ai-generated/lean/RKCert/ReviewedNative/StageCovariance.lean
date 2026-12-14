module

public import RKResearch.OrderConditions
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

public section

namespace RKResearch.Certified.StageCovariance

open FiniteRootedTree
open scoped FiniteRootedTree Matrix BigOperators

section Transport

variable {I J R : Type*} [Fintype I] [Fintype J] [CommSemiring R]
variable {A : Matrix I I R} {B : Matrix J J R} {S : Matrix J I R}

theorem intertwine_of_mul_eq (h : B * S = S * A) (v : I → R) :
    B *ᵥ (S *ᵥ v) = S *ᵥ (A *ᵥ v) := by
  simpa only [Matrix.mulVec_mulVec] using
    congrArg (fun M : Matrix J I R => M *ᵥ v) h

/-- One common rooted induction: require a product law only for grafts
within the requested order, not multiplicativity of the stage map. -/
theorem phi_eq_of_paid_graft (L : (I → R) → (J → R))
    (one : L 1 = 1) (advance : ∀ v, B *ᵥ L v = L (A *ᵥ v))
    {p : ℕ}
    (graft : ∀ u v : FiniteRootedTree, (u.order : ℕ) + (v.order : ℕ) ≤ p →
      L (Φ u A * (A *ᵥ Φ v A)) = L (Φ u A) * L (A *ᵥ Φ v A))
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ p) :
    Φ t B = L (Φ t A) := by
  induction t with
  | leaf => simpa only [Φ] using one.symm
  | butcherProduct u v ihu ihv =>
    have huv : (u.order : ℕ) + (v.order : ℕ) ≤ p := by
      simpa only [FiniteRootedTree.order, PNat.add_coe] using ht
    have hu := (Nat.le_add_right (u.order : ℕ) (v.order : ℕ)).trans huv
    have hv := (Nat.le_add_left (v.order : ℕ) (u.order : ℕ)).trans huv
    simpa only [Φ, ihu hu, ihv hv, advance] using (graft u v huv).symm

/-- A low-order left factor suffices: in a paid graft one of the two
rooted factors has at most `d` vertices. -/
theorem phi_exact_of_small_left
    (one : S *ᵥ (1 : I → R) = 1)
    (advance : ∀ v, B *ᵥ (S *ᵥ v) = S *ᵥ (A *ᵥ v))
    {d : ℕ}
    (small : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ d → ∀ v : I → R,
      S *ᵥ (Φ t A * v) = (S *ᵥ Φ t A) * (S *ᵥ v))
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2 * d) :
    Φ t B = S *ᵥ Φ t A := by
  refine phi_eq_of_paid_graft (fun v => S *ᵥ v) one advance (p := 2 * d) ?_ t ht
  intro u v huv
  by_cases hu : (u.order : ℕ) ≤ d
  · exact small u hu (A *ᵥ Φ v A)
  · have hv : ((leaf ◂ v).order : ℕ) ≤ d := by
      simp only [FiniteRootedTree.order, PNat.add_coe, PNat.one_coe]
      omega
    simpa only [Φ, one_mul, mul_one, mul_comm] using small (leaf ◂ v) hv (Φ u A)

end Transport

/-- Constancy within one physical row support, with no required live pivot. -/
@[expose] def SupportConstant {I J R : Type*} [Zero R]
    (S : Matrix J I R) (i : J) (u : I → R) : Prop :=
  ∀ j k, S i j ≠ 0 → S i k ≠ 0 → u j = u k

section Support

variable {I J R : Type*} [Fintype I] [CommSemiring R]
variable {S : Matrix J I R}

private theorem rowMass (one : S *ᵥ (1 : I → R) = 1) (i : J) :
    (∑ j : I, S i j) = 1 := by
  simpa only [Matrix.mulVec_apply_eq_sum, Pi.one_apply, mul_one] using congrFun one i

/-- A row does not see a product discrepancy when either factor is
constant on its support. This proof uses no subtraction. -/
theorem row_mulVec_mul_of_supportConstant (one : S *ᵥ (1 : I → R) = 1)
    (i : J) {u : I → R} (flat : SupportConstant S i u) (v : I → R) :
    (S *ᵥ (u * v)) i = (S *ᵥ u) i * (S *ᵥ v) i := by
  classical
  have anchor (j : I) (hj : S i j ≠ 0) : (S *ᵥ u) i = u j := by
    calc
      _ = (∑ k : I, S i k) * u j := by
        rw [Matrix.mulVec_apply_eq_sum S u i, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro k _
        by_cases hk : S i k = 0
        · simp only [hk, zero_mul]
        · rw [flat k j hk hj]
      _ = _ := by rw [rowMass one i, one_mul]
  calc
    _ = ∑ j : I, (S *ᵥ u) i * (S i j * v j) := by
      rw [Matrix.mulVec_apply_eq_sum S (u * v) i]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hj : S i j = 0
      · simp only [hj, zero_mul, mul_zero]
      · rw [anchor j hj, Pi.mul_apply, mul_left_comm]
    _ = _ := by rw [← Finset.mul_sum, ← Matrix.mulVec_apply_eq_sum S v i]

variable [Fintype J]
variable {A : Matrix I I R} {B : Matrix J J R}

/-- Exact stage transport through grade `2*d-1` (tree order `2*d`).
The support test is only on the source trees of orders at most `d`. -/
theorem phi_exact_of_supportConstant
    (one : S *ᵥ (1 : I → R) = 1) (h : B * S = S * A) {d : ℕ}
    (flat : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ d →
      ∀ i, SupportConstant S i (Φ t A))
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2 * d) :
    Φ t B = S *ᵥ Φ t A := by
  refine phi_exact_of_small_left one (intertwine_of_mul_eq h) ?_ t ht
  intro u hu v
  exact funext fun i => row_mulVec_mul_of_supportConstant one i (flat u hu i) v

end Support

section Defects

variable {I J R : Type*} [Fintype I] [CommRing R]

/-- Product of the images minus the image of the product, in physical
target coordinates. No row-mass hypothesis is needed for bilinearity. -/
@[expose] def gamma (S : Matrix J I R) (u v : I → R) : J → R :=
  (S *ᵥ u) * (S *ᵥ v) - (S *ᵥ (u * v))

theorem gamma_comm (S : Matrix J I R) (u v : I → R) :
    gamma S u v = gamma S v u := by simp only [gamma, mul_comm]

theorem gamma_add_left (S : Matrix J I R) (u v w : I → R) :
    gamma S (u + v) w = gamma S u w + gamma S v w := by
  simp only [gamma, add_mul, Matrix.mulVec_add]
  ring

theorem gamma_smul_left (S : Matrix J I R) (a : R) (u v : I → R) :
    gamma S (a • u) v = a • gamma S u v := by
  simp only [gamma, smul_mul_assoc, Matrix.mulVec_smul, smul_sub]

theorem gamma_add_right (S : Matrix J I R) (u v w : I → R) :
    gamma S u (v + w) = gamma S u v + gamma S u w := by
  rw [gamma_comm S u (v + w), gamma_add_left, gamma_comm S v u, gamma_comm S w u]

theorem gamma_smul_right (S : Matrix J I R) (a : R) (u v : I → R) :
    gamma S u (a • v) = a • gamma S u v := by
  rw [gamma_comm S u (a • v), gamma_smul_left, gamma_comm S v u]

private theorem sum_fold_strict_pair {K V : Type*} [Fintype K] [LinearOrder K]
    [AddCommMonoid V] (f : K → K → V) (diag : ∀ j, f j j = 0) :
    (∑ j : K, ∑ k : K, f j k) =
      ∑ j : K, ∑ k : K, if j < k then f j k + f k j else 0 := by
  have split (j k : K) :
      f j k = ((if j < k then f j k else 0) + (if k < j then f j k else 0)) := by
    rcases lt_trichotomy j k with hj | he | hk
    · simp only [ite_eq_left hj, ite_eq_right (not_lt_of_gt hj), add_zero]
    · subst k
      simp only [lt_irrefl, ite_false, diag, add_zero]
    · simp only [ite_eq_right (not_lt_of_gt hk), ite_eq_left hk, zero_add]
  have swap :
      (∑ j : K, ∑ k : K, if k < j then f j k else 0) =
        ∑ j : K, ∑ k : K, if j < k then f k j else 0 :=
    Finset.sum_comm
  calc
    _ = ∑ j : K, ∑ k : K,
        ((if j < k then f j k else 0) + (if k < j then f j k else 0)) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => split j k
    _ = (∑ j : K, ∑ k : K, if j < k then f j k else 0) +
        (∑ j : K, ∑ k : K, if j < k then f k j else 0) := by
      simp only [Finset.sum_add_distrib, swap]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : j < k
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, add_zero]

/-- Unordered-pair row formula, valid in characteristic two as written. -/
theorem gamma_row [LinearOrder I] (S : Matrix J I R) (one : S *ᵥ (1 : I → R) = 1)
    (u v : I → R) (i : J) :
    gamma S u v i = - (∑ j : I, ∑ k : I,
      if j < k then S i j * S i k * (u j - u k) * (v j - v k) else 0) := by
  let e (j k : I) := S i j * u j * (S i k * (v j - v k))
  have hfull :
      (∑ j : I, ∑ k : I, e j k) =
        (∑ j : I, S i j * (u j * v j)) -
          (∑ j : I, S i j * u j) * (∑ k : I, S i k * v k) := by
    calc
      _ = ∑ j : I, ∑ k : I,
          ((S i j * (u j * v j)) * S i k - (S i j * u j) * (S i k * v k)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        dsimp only [e]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, rowMass one i,
          mul_one, ← Finset.sum_mul]
  calc
    _ = - (∑ j : I, ∑ k : I, e j k) := by
      rw [hfull, neg_sub]
      simp only [gamma, Pi.sub_apply, Pi.mul_apply, Matrix.mulVec_apply_eq_sum]
    _ = _ := by
      refine congrArg Neg.neg ((sum_fold_strict_pair e ?_).trans ?_)
      · intro j
        simp only [e, sub_self, mul_zero]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases h : j < k
        · simp only [ite_eq_left h, e]
          ring
        · simp only [ite_eq_right h]

variable [Fintype J]

/-- Stage discrepancy, not yet paired against the output weights. -/
@[expose] def delta (A : Matrix I I R) (B : Matrix J J R) (S : Matrix J I R)
    (t : FiniteRootedTree) : J → R := Φ t B - (S *ᵥ Φ t A)

variable {A : Matrix I I R} {B : Matrix J J R} {S : Matrix J I R}

theorem delta_leaf (one : S *ᵥ (1 : I → R) = 1) :
    delta A B S leaf = 0 := by
  simp only [delta, Φ, one, sub_self]

theorem delta_unary (h : B * S = S * A) (t : FiniteRootedTree) :
    delta A B S (leaf ◂ t) = B *ᵥ delta A B S t := by
  simp only [delta, Φ, one_mul, Matrix.mulVec_sub, intertwine_of_mul_eq h]

/-- The companion source profile is still `Φ (t # u) A`, whose product
formula is already `Φ_rootedSum`. Do not project away that profile when
forming a closure of paired states. -/
theorem delta_rootedSum (t u : FiniteRootedTree) :
    delta A B S (t # u) =
      gamma S (Φ t A) (Φ u A) + delta A B S t * (S *ᵥ Φ u A) +
        (S *ᵥ Φ t A) * delta A B S u + delta A B S t * delta A B S u := by
  simp only [delta, Φ_rootedSum, gamma]
  ring

end Defects
end RKResearch.Certified.StageCovariance
