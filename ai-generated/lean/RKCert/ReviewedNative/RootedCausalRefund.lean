module

public import RKCert.ReviewedNative.FiniteRootedSeriesCertificate
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

@[expose] public section

/-! A rank-one primitive edit, using the original graded spaces of actual
rooted stage profiles. The paid moment equations supply their own units
over any commutative coefficient ring. -/
namespace RKResearch.Certified.Graded.RootedRefund

open RKResearch FiniteRootedTree RKResearch.FiniteSeries
open scoped FiniteRootedTree Matrix

variable {ι R : Type*} [CommRing R]

/-- Subtract the literal column-times-row matrix. -/
def edited (A : Matrix ι ι R) (d r : ι → R) : Matrix ι ι R :=
  A - Matrix.vecMulVec d r

/-- A lower-triangular correction preserves lower triangularity. -/
theorem edited_lowerTriangular [LT ι] {A : Matrix ι ι R} {d r : ι → R}
    (hA : A.IsLowerTriangular)
    (hcor : (Matrix.vecMulVec d r).IsLowerTriangular) :
    (edited A d r).IsLowerTriangular := by
  intro i k hik
  simp only [edited, Matrix.sub_apply, hA hik, hcor hik, sub_zero]

/-- A correction vanishing on the diagonal preserves the diagonal. -/
theorem edited_diag {A : Matrix ι ι R} {d r : ι → R}
    (hcor : ∀ i, d i * r i = 0) (i : ι) : edited A d r i i = A i i := by
  simp only [edited, Matrix.sub_apply, Matrix.vecMulVec_apply, hcor, sub_zero]

/-- An explicit correction preserves strict lower triangularity. -/
theorem edited_strictLower [LE ι] {A : Matrix ι ι R} {d r : ι → R}
    (hA : ∀ i k, i ≤ k → A i k = 0)
    (hcor : ∀ i k, i ≤ k → d i * r k = 0) :
    ∀ i k, i ≤ k → edited A d r i k = 0 := by
  intro i k hik
  simp only [edited, Matrix.sub_apply, Matrix.vecMulVec_apply, hA i k hik, hcor i k hik, sub_zero]

variable [Fintype ι]

theorem mat_edited (A : Matrix ι ι R) (d r u : ι → R) :
    mat (edited A d r) u = mat A u - row r u • d := by
  classical
  ext i
  simp only [edited, mat_apply, row_apply, Matrix.mulVec_apply_eq_sum, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem grade_attach (t u : FiniteRootedTree) :
    treeGrade (t ◂ u) = treeGrade t + (treeGrade u + 1) := by
  have h := treeGrade_succ (t ◂ u)
  have ht := treeGrade_succ t
  have hu := treeGrade_succ u
  simp only [order, PNat.add_coe] at h
  omega

theorem nodes_edited {A : Matrix ι ι R} {j : ℕ} {d r : ι → R}
    (hr : treeSpace A (j - 1) ≤ (row r).ker) :
    nodes (edited A d r) = nodes A := by
  have h₁ : (1 : ι → R) ∈ treeSpace A (j - 1) := by
    simpa only [Φ] using Φ_mem_treeSpace A .leaf (j := j - 1)
      (by have := treeGrade_succ (.leaf : FiniteRootedTree); simp only [treeGrade_leaf] at this; omega)
  have hr₁ : row r (1 : ι → R) = 0 := hr h₁
  change mat (edited A d r) 1 = mat A 1
  rw [mat_edited, hr₁, zero_smul, sub_zero]

private theorem mat_edited_mem {A : Matrix ι ι R} {j m : ℕ} {d r u : ι → R}
    (hd : d ∈ treeSpace A (j + 1)) (hr : treeSpace A (j - 1) ≤ (row r).ker)
    (hu : u ∈ treeSpace A m) :
    mat (edited A d r) u ∈ treeSpace A (m + 1) := by
  rw [mat_edited]
  refine (treeSpace A (m + 1)).sub_mem (mat_treeSpace A m hu) ?_
  by_cases h : m < j
  · have hru : row r u = 0 := hr (treeSpace_mono A (by omega : m ≤ j - 1) hu)
    rw [hru, zero_smul]
    exact (treeSpace A (m + 1)).zero_mem
  · exact (treeSpace A (m + 1)).smul_mem _ (treeSpace_mono A (by omega) hd)

/-- The edit does not create a new filtered stage direction: each edited
tree column is still in its original, actual tree span. -/
theorem edited_tree_mem {A : Matrix ι ι R} {j : ℕ} {d r : ι → R}
    (hd : d ∈ treeSpace A (j + 1)) (hr : treeSpace A (j - 1) ≤ (row r).ker)
    (t : FiniteRootedTree) : Φ t (edited A d r) ∈ treeSpace A (treeGrade t) := by
  induction t with
  | leaf => simp only [Φ, treeGrade_leaf]; exact Φ_mem_treeSpace A .leaf (by decide)
  | butcherProduct t u ihT ihU =>
    rw [grade_attach, Φ]
    change Φ t (edited A d r) * mat (edited A d r) (Φ u (edited A d r)) ∈ _
    exact treeSpace_mul ihT (mat_edited_mem hd hr ihU)

/-- Graded telescope for the actual trees. The family of difference spaces
need only absorb a new inserted column, original advances and true side
profiles. Both nested and independent branch edits are allowed. -/
theorem edited_tree_sub_mem {A : Matrix ι ι R} {j : ℕ} {d r : ι → R}
    (hd : d ∈ treeSpace A (j + 1)) (hr : treeSpace A (j - 1) ≤ (row r).ker)
    (J : ℕ → Submodule R (ι → R))
    (insert : ∀ m, j + 1 ≤ m → d ∈ J m)
    (advance : ∀ m {u : ι → R}, u ∈ J m → mat A u ∈ J (m + 1))
    (multiply : ∀ m n {u v : ι → R}, u ∈ J m → v ∈ treeSpace A n → u * v ∈ J (m + n))
    (t : FiniteRootedTree) : Φ t (edited A d r) - Φ t A ∈ J (treeGrade t) := by
  induction t with
  | leaf => simp only [Φ, sub_self]; exact (J _).zero_mem
  | butcherProduct t u ihT ihU =>
    have memB : mat (edited A d r) (Φ u (edited A d r)) ∈ treeSpace A (treeGrade u + 1) :=
      mat_edited_mem hd hr (edited_tree_mem hd hr u)
    have memA : Φ t A ∈ treeSpace A (treeGrade t) :=
      Φ_mem_treeSpace A t (by rw [treeGrade_succ])
    have hU : mat (edited A d r) (Φ u (edited A d r)) - mat A (Φ u A) ∈ J (treeGrade u + 1) := by
      rw [mat_edited]
      have e :
          mat A (Φ u (edited A d r)) - row r (Φ u (edited A d r)) • d - mat A (Φ u A) =
          mat A (Φ u (edited A d r) - Φ u A) - row r (Φ u (edited A d r)) • d := by
        rw [map_sub, sub_right_comm]
      rw [e]
      refine (J _).sub_mem (advance _ ihU) ?_
      by_cases h : treeGrade u < j
      · have hquiet : row r (Φ u (edited A d r)) = 0 :=
          hr (treeSpace_mono A (by omega : treeGrade u ≤ j - 1) (edited_tree_mem hd hr u))
        rw [hquiet, zero_smul]
        exact (J _).zero_mem
      · exact (J _).smul_mem _ (insert _ (by omega))
    have term₁ := multiply _ _ ihT memB
    have term₂ := multiply _ _ hU memA
    rw [Nat.add_comm (treeGrade u + 1) (treeGrade t), mul_comm] at term₂
    rw [grade_attach, Φ, Φ]
    change Φ t (edited A d r) * mat (edited A d r) (Φ u (edited A d r)) -
        Φ t A * mat A (Φ u A) ∈ J (treeGrade t + (treeGrade u + 1))
    have e : ∀ x x' y y' : ι → R, x' * y' - x * y =
        (x' - x) * y' + x * (y' - y) := by
      intro x x' y y'
      ring
    rw [e]
    exact (J _).add_mem term₁ term₂

open scoped BigOperators

section Paid

variable {ι K : Type*} [Fintype ι] [CommRing K]
variable {A : Matrix ι ι K} {b : ι → K} {p : ℕ}

private theorem probe_mat_normTree (ho : HasOrder p A b)
    (t : FiniteRootedTree) (k : ℕ) (pay : k + (t.order : ℕ) + 1 ≤ p) :
    ((k + 1 : ℕ) : K) * probe A b k (mat A (normTree A t)) =
      probe A b 0 (normTree A t) - probe A b (k + 1) (normTree A t) := by
  set n := (t.order : ℕ) with nt
  have on : ((.leaf ◂ t).order : ℕ) = n + 1 := by
    simp only [order, PNat.add_coe, PNat.one_coe, nt]
    omega
  have h₀ : (n : K) * probe A b 0 (normTree A t) = 1 := by
    simpa only [Nat.zero_add, ← nt] using probe_normTree ho t 0 (by omega)
  have h₁ : ((k + 1 + n : ℕ) : K) * probe A b (k + 1) (normTree A t) = 1 := by
    simpa only [← nt] using probe_normTree ho t (k + 1) (by omega)
  have hz := probe_normTree ho (.leaf ◂ t) k (by rw [on]; omega)
  rw [normTree_unary, on, map_smul, smul_eq_mul, ← nt, ← mul_assoc] at hz
  have hz' : ((k + 1 + n : ℕ) : K) * (n : K) *
      probe A b k (mat A (normTree A t)) = 1 := by
    rw [show k + 1 + n = k + (n + 1) by omega]
    exact hz
  -- Clear the two paid factors together; no field cancellation or division is needed.
  let q : K := ((k + 1 + n : ℕ) : K)
  have qn : IsUnit (q * (n : K)) := IsUnit.of_mul_eq_one _ hz'
  apply qn.mul_left_cancel
  calc
    q * (n : K) * (((k + 1 : ℕ) : K) * probe A b k (mat A (normTree A t))) =
        ((k + 1 : ℕ) : K) * (q * (n : K) * probe A b k (mat A (normTree A t))) := by ring
    _ = ((k + 1 : ℕ) : K) := by rw [hz', mul_one]
    _ = q - (n : K) := by simp [q]
    _ = q * (n : K) * (probe A b 0 (normTree A t) - probe A b (k + 1) (normTree A t)) := by
      rw [mul_sub]
      congr 1
      · rw [mul_assoc, h₀, mul_one]
      · rw [mul_comm q, mul_assoc, h₁, mul_one]

/-- The paid monomial form of the upper primitive: multiplication by
k+1 transposes A on a true degree-bounded input to 1 - X^(k+1). -/
theorem probe_mat_eq (ho : HasOrder p A b) {m k : ℕ} {u : ι → K}
    (hu : u ∈ treeSpace A m) (pay : k + m + 2 ≤ p) :
    ((k + 1 : ℕ) : K) * probe A b k (mat A u) =
      probe A b 0 u - probe A b (k + 1) u := by
  let L := ((k + 1 : ℕ) : K) • ((probe A b k).comp (mat A)) -
    (probe A b 0 - probe A b (k + 1))
  have kills : treeSpace A m ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    have law := probe_mat_normTree ho t k (by omega)
    have eq : L (normTree A t) = 0 := sub_eq_zero.mpr law
    have unit := forestFactorial_isUnit ho t (ht.trans (by omega))
    rw [normTree, map_smul, smul_eq_mul] at eq
    exact unit.mul_left_cancel (eq.trans (mul_zero _).symm)
  exact sub_eq_zero.mp (kills hu)

private theorem probe_mul_normTree_aux (ho : HasOrder p A b)
    (s t : FiniteRootedTree) (k : ℕ)
    (pay : k + treeGrade t + (s.order : ℕ) ≤ p) :
    probe A b k (normTree A t * normTree A s) =
      probe A b (k + treeGrade t) (normTree A s) := by
  have o : (((t # s).order : ℕ)) = treeGrade t + (s.order : ℕ) := by
    have h := treeGrade_succ (t # s)
    rw [treeGrade_rootedSum] at h
    have hs := treeGrade_succ s
    omega
  rw [← normTree_rootedSum]
  have a := probe_normTree ho (t # s) k (by rw [o]; omega)
  have u := probe_normTree ho s (k + treeGrade t) pay
  rw [o, ← Nat.add_assoc] at a
  exact (IsUnit.of_mul_eq_one _ a).mul_left_cancel (a.trans u.symm)

/-- A forest-normalized original rooted side factor is the corresponding
clock power in a paid product with an original stage column. -/
theorem probe_mul_normTree (ho : HasOrder p A b) {m k : ℕ} {u : ι → K}
    (hu : u ∈ treeSpace A m) (t : FiniteRootedTree)
    (pay : k + treeGrade t + m + 1 ≤ p) :
    probe A b k (normTree A t * u) = probe A b (k + treeGrade t) u := by
  let L := (probe A b k).comp (diag (normTree A t)) - probe A b (k + treeGrade t)
  have kills : treeSpace A m ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    have law := probe_mul_normTree_aux ho s t k (by omega)
    have eq : L (normTree A s) = 0 := sub_eq_zero.mpr law
    have unit := forestFactorial_isUnit ho s (hs.trans (by omega))
    rw [normTree, map_smul, smul_eq_mul] at eq
    exact unit.mul_left_cancel (eq.trans (mul_zero _).symm)
  exact sub_eq_zero.mp (kills hu)


/-- Actual grade-m columns whose remaining paid scalar moments vanish.
These submodules are sufficient to contain every edited difference. -/
def momentIdeal (A : Matrix ι ι K) (b : ι → K) (p m : ℕ) : Submodule K (ι → K) :=
  treeSpace A m ⊓ ⨅ k : {k : ℕ // k + m + 1 ≤ p}, (probe A b k.1).ker

theorem mem_momentIdeal {m : ℕ} {u : ι → K} :
    u ∈ momentIdeal A b p m ↔
      u ∈ treeSpace A m ∧ ∀ k : ℕ, k + m + 1 ≤ p → probe A b k u = 0 := by
  simp only [momentIdeal, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · rintro ⟨h, H⟩
    exact ⟨h, fun k hk => H ⟨k, hk⟩⟩
  · rintro ⟨h, H⟩
    exact ⟨h, fun k => H k.1 k.2⟩

/-- When the stage grade increases, the remaining paid probe window shrinks. -/
theorem momentIdeal_mono {m n : ℕ} (h : m ≤ n) :
    momentIdeal A b p m ≤ momentIdeal A b p n := by
  intro u hu
  obtain ⟨inE, kill⟩ := mem_momentIdeal.mp hu
  exact mem_momentIdeal.mpr ⟨treeSpace_mono A h inE, fun k pay => kill k (by omega)⟩

private theorem mat_mem_momentIdeal_of_flat_probes (ho : HasOrder p A b)
    {m : ℕ} {u : ι → K} (hu : u ∈ treeSpace A m)
    (flat : ∀ k : ℕ, k + m + 2 ≤ p → probe A b (k + 1) u = probe A b 0 u) :
    mat A u ∈ momentIdeal A b p (m + 1) := by
  refine mem_momentIdeal.mpr ⟨mat_treeSpace A m hu, ?_⟩
  intro k pay
  have law := probe_mat_eq ho (k := k) hu (by omega)
  rw [flat k (by omega), sub_self] at law
  have unit : IsUnit (((k + 1 : ℕ) : K)) :=
    ho.hasQuadratureOrder.isUnit (by omega) (by omega)
  exact unit.mul_left_cancel (law.trans (mul_zero _).symm)

theorem mat_mem_momentIdeal (ho : HasOrder p A b) {m : ℕ} {u : ι → K}
    (hu : u ∈ momentIdeal A b p m) :
    mat A u ∈ momentIdeal A b p (m + 1) := by
  obtain ⟨uE, zero⟩ := mem_momentIdeal.mp hu
  apply mat_mem_momentIdeal_of_flat_probes ho uE
  intro k pay
  rw [zero (k + 1) (by omega), zero 0 (by omega)]

theorem mul_mem_momentIdeal (ho : HasOrder p A b) {m n : ℕ} {u w : ι → K}
    (hu : u ∈ momentIdeal A b p m) (hw : w ∈ treeSpace A n) :
    u * w ∈ momentIdeal A b p (m + n) := by
  obtain ⟨uE, zero⟩ := mem_momentIdeal.mp hu
  refine mem_momentIdeal.mpr ⟨treeSpace_mul uE hw, ?_⟩
  intro k pay
  let L := (probe A b k).comp (diag u)
  have kills : treeSpace A n ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    have g : treeGrade t ≤ n := by have := treeGrade_succ t; omega
    have eq : L (normTree A t) = 0 := by
      change probe A b k (u * normTree A t) = 0
      rw [mul_comm, probe_mul_normTree ho uE t (by omega)]
      exact zero _ (by omega)
    have unit := forestFactorial_isUnit ho t (ht.trans (by omega))
    rw [normTree, map_smul, smul_eq_mul] at eq
    exact unit.mul_left_cancel (eq.trans (mul_zero _).symm)
  exact kills hw

/-- A weighted clock mark on an actual clock eigenvector scales the
unmarked output, even if the vector is not a pure column. -/
theorem probe_clock_eigen {v : ι → K} {cstar : K}
    (clock : diag (nodes A) v = cstar • v) (k : ℕ) :
    probe A b k v = cstar ^ k * row b v := by
  have point (i : ι) : (nodes A i) ^ k * v i = cstar ^ k * v i := by
    have eig : nodes A i * v i = cstar * v i := congrFun clock i
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (nodes A i) ^ (k + 1) * v i =
            (nodes A i) ^ k * ((nodes A i) * v i) := by rw [pow_succ, mul_assoc]
        _ = cstar * ((nodes A i) ^ k * v i) := by rw [eig]; ring
        _ = cstar ^ (k + 1) * v i := by rw [ih, pow_succ]; ring
  change (∑ i, (b i * (nodes A i) ^ k) * v i) = cstar ^ k * ∑ i, b i * v i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, point]
  ring

private theorem defect_mem_momentIdeal (ho : HasOrder p A b) {j n : ℕ}
    {v : ι → K} {a cstar : K} (hv : v ∈ treeSpace A j)
    (clock : diag (nodes A) v = cstar • v) (quiet : row b v = 0)
    (bound : j + 1 ≤ n) : mat A v - a • v ∈ momentIdeal A b p n := by
  have vPaid : v ∈ momentIdeal A b p j := by
    refine mem_momentIdeal.mpr ⟨hv, ?_⟩
    intro k _
    rw [probe_clock_eigen clock, quiet, mul_zero]
  apply momentIdeal_mono bound
  exact (momentIdeal A b p (j + 1)).sub_mem (mat_mem_momentIdeal ho vPaid)
    ((momentIdeal A b p (j + 1)).smul_mem _ (momentIdeal_mono (Nat.le_succ j) vPaid))

/-- An inserted column with the actual required grade and paid clock
moments suffices by the same rooted telescope, regardless of its source. -/
theorem hasOrder_edited_of_paid_defect (ho : HasOrder p A b)
    {j : ℕ} {d r : ι → K} (hd : d ∈ momentIdeal A b p (j + 1))
    (hr : treeSpace A (j - 1) ≤ (row r).ker) :
    HasOrder p (edited A d r) b := by
  intro t ht
  have diff :=
    edited_tree_sub_mem (mem_momentIdeal.mp hd).1 hr (momentIdeal A b p)
      (fun _ h => momentIdeal_mono h hd)
      (fun _ {_} hu => mat_mem_momentIdeal ho hu)
      (fun _ _ {_ _} hu hw => mul_mem_momentIdeal ho hu hw) t
  have out := (mem_momentIdeal.mp diff).2 0
    (by simpa only [zero_add, treeGrade_succ] using ht)
  have eq : b ⬝ᵥ Φ t (edited A d r) = b ⬝ᵥ Φ t A := by
    simpa only [probe, pow_zero, mul_one, map_sub, sub_eq_zero, row_apply] using out
  rw [eq]
  exact ho t ht

/-- The rank-one refund preserves every paid ordinary rooted output.
It uses the literal reviewed trees, not only the clock/primitive words. -/
theorem hasOrder_edited (ho : HasOrder p A b) {j : ℕ} {v r : ι → K} {a cstar : K}
    (hv : v ∈ treeSpace A j) (clock : diag (nodes A) v = cstar • v)
    (quiet : row b v = 0) (hr : treeSpace A (j - 1) ≤ (row r).ker) :
    HasOrder p (edited A (mat A v - a • v) r) b := by
  exact hasOrder_edited_of_paid_defect ho (defect_mem_momentIdeal ho hv clock quiet le_rfl) hr

/-- Ordinary order, physical clocks, and the selected eigenvalue survive over a commutative ring. -/
theorem refund_preserves_order_and_clocks (ho : HasOrder p A b)
    {j : ℕ} {v r : ι → K} {a cstar : K}
    (hv : v ∈ treeSpace A j) (clock : diag (nodes A) v = cstar • v) (quiet : row b v = 0)
    (hr : treeSpace A (j - 1) ≤ (row r).ker) (select : row r v = 1) :
    let A' := edited A (mat A v - a • v) r
    HasOrder p A' b ∧ nodes A' = nodes A ∧ mat A' v = a • v := by
  dsimp only
  refine ⟨hasOrder_edited ho hv clock quiet hr, nodes_edited hr, ?_⟩
  rw [mat_edited, select, one_smul, sub_sub_cancel]

/-- At the numerical terminal clock, advancing an eigenvector pays zero
even if the original unmarked output on that eigenvector is nonzero. -/
theorem mat_mem_momentIdeal_of_clock_one (ho : HasOrder p A b) {j : ℕ}
    {v : ι → K} (hv : v ∈ treeSpace A j) (clock : diag (nodes A) v = v) :
    mat A v ∈ momentIdeal A b p (j + 1) := by
  apply mat_mem_momentIdeal_of_flat_probes ho hv
  intro k _
  have same (m : ℕ) : probe A b m v = row b v := by
    have e : diag (nodes A) v = (1 : K) • v := by rw [clock, one_smul]
    simpa only [one_pow, one_mul] using probe_clock_eigen e m
  rw [same, same]

/-- Terminal-clock refund with no assumption on the original output
weight of the selected direction. This does not assert a rank drop. -/
theorem refund_at_clock_one (ho : HasOrder p A b) {j : ℕ}
    {v r : ι → K} (hv : v ∈ treeSpace A j) (clock : diag (nodes A) v = v)
    (hr : treeSpace A (j - 1) ≤ (row r).ker) (select : row r v = 1) :
    let A' := edited A (mat A v) r
    HasOrder p A' b ∧ nodes A' = nodes A ∧ mat A' v = 0 := by
  refine ⟨hasOrder_edited_of_paid_defect ho (mat_mem_momentIdeal_of_clock_one ho hv clock) hr,
    nodes_edited hr, ?_⟩
  rw [mat_edited, select, one_smul, sub_self]

/-- If one additional output on the inserted column is paid, this edit
also leaves the weighted tableau row unchanged. -/
theorem refund_at_clock_one_preserves_weighted_row (ho : HasOrder p A b) {j : ℕ}
    {v r : ι → K} (hv : v ∈ treeSpace A j) (clock : diag (nodes A) v = v)
    (pay : j + 2 ≤ p) : b ᵥ* edited A (mat A v) r = b ᵥ* A := by
  have h := (mem_momentIdeal.mp (mat_mem_momentIdeal_of_clock_one ho hv clock)).2 0 (by omega)
  have zero : b ⬝ᵥ mat A v = 0 := by
    simpa only [probe, pow_zero, mul_one, row_apply] using h
  rw [edited, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, zero, zero_smul, sub_zero]

end Paid

end RKResearch.Certified.Graded.RootedRefund
