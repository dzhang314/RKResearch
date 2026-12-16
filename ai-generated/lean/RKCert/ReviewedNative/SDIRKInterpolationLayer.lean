module

public import RKCert.ReviewedNative.TwoDonorDense
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Exact SDIRK interpolation staircase over commutative rings

The diagonal correction buys a full next grade of local tree purity.
Unit-difference Vandermonde tables pay the input and output moments
over rings. The final unused moment is set to zero, so the next bush
fails without inverting its size.
-/

namespace RKResearch.Certified.SDIRKInterpolationLayer

open FiniteRootedTree TwoDonorDense
open scoped Matrix FiniteRootedTree BigOperators

section Row

variable {ι η R : Type*} [Fintype ι] [Fintype η] [CommSemiring R]

/-- One local induction for a cleared row action. The incoming
read may come from individually pure predecessors or from a linear
decoder on their actual normalized columns. -/
theorem pureAt_of_cleared_action {A : Matrix ι ι R} {i : ι} {d : ℕ} (hd : 1 < d)
    (x : R)
    (action : ∀ t : FiniteRootedTree, (t.order : ℕ) < d →
      normalized A t i = x ^ ((t.order : ℕ) - 1) →
      ((t.order : ℕ) : R) * (A *ᵥ normalized A t) i = x ^ (t.order : ℕ)) :
    clocks A i = x ∧ PureAt A i d := by
  have hc : clocks A i = x := by
    have h := action leaf (by simpa only [order, PNat.one_coe] using hd)
      (by simp [normalized_leaf, order])
    simpa [clocks, normalized_leaf, order] using h
  refine ⟨hc, ?_⟩
  intro t
  rw [hc]
  induction t with
  | leaf =>
    intro _
    simp [normalized_leaf]
  | butcherProduct t u iht ihu =>
    intro htu
    have hsum : (t.order : ℕ) + (u.order : ℕ) ≤ d := by
      simpa only [order, PNat.add_coe] using htu
    have htpos := t.order.pos
    have hupos := u.order.pos
    rw [normalized_join]
    change normalized A t i * (((u.order : ℕ) : R) * (A *ᵥ normalized A u) i) =
      x ^ (((t ◂ u).order : ℕ) - 1)
    rw [iht (by omega), action u (by omega) (ihu (by omega)), ← pow_add]
    congr 1
    simp only [order, PNat.add_coe]
    omega

/-- A new row with one diagonal tap and taps to earlier pure rows is pure
through grade `d` if its scalar row integrates the smaller powers.
The moments are cleared, so this induction uses no inverses. -/
theorem pureAt_of_row_moments {A : Matrix ι ι R} {i : ι} {d : ℕ} (hd : 1 < d)
    (earlier : η → ι) (tap : η → R) (γ x : R)
    (row : ∀ v : ι → R, (A *ᵥ v) i = γ * v i + ∑ j, tap j * v (earlier j))
    (prev : ∀ j, PureAt A (earlier j) (d - 1))
    (moment : ∀ m : ℕ, 0 < m → m < d →
      (m : R) * (γ * x ^ (m - 1) +
        ∑ j, tap j * clocks A (earlier j) ^ (m - 1)) = x ^ m) :
    clocks A i = x ∧ PureAt A i d := by
  apply pureAt_of_cleared_action hd x
  intro t ht own
  rw [row, own]
  have reads (j : η) :
      normalized A t (earlier j) = clocks A (earlier j) ^ ((t.order : ℕ) - 1) :=
    prev j t (by omega)
  simp_rw [reads]
  exact moment (t.order : ℕ) t.order.pos ht

end Row

section Interpolation

variable {ι η R : Type*} [Fintype ι] [Fintype η] [CommRing R]

/-- Write the incoming taps as the integrated cardinal reads minus the
diagonal times the cardinal reads at the new clock. The two scalar
interpolation identities then pay exactly the cleared row moments. -/
theorem pureAt_of_interpolation {A : Matrix ι ι R} {i : ι} {d : ℕ} (hd : 1 < d)
    (earlier : η → ι) (ν w : η → R) (γ x : R)
    (row : ∀ v : ι → R, (A *ᵥ v) i =
      γ * v i + ∑ j, (w j - γ * ν j) * v (earlier j))
    (prev : ∀ j, PureAt A (earlier j) (d - 1))
    (evaluate : ∀ k : ℕ, k + 1 < d →
      (∑ j, ν j * clocks A (earlier j) ^ k) = x ^ k)
    (integrate : ∀ k : ℕ, k + 1 < d →
      ((k + 1 : ℕ) : R) * (∑ j, w j * clocks A (earlier j) ^ k) = x ^ (k + 1)) :
    clocks A i = x ∧ PureAt A i d := by
  apply pureAt_of_row_moments hd earlier (fun j => w j - γ * ν j) γ x row prev
  intro m hm hmd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one]
  simp_rw [sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, evaluate k hmd,
    add_comm (γ * x ^ k), sub_add_cancel]
  exact integrate k hmd

end Interpolation

section Output

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- On a pure output support the scalar quadrature pays every ordinary
order equation. No factorial cancellation is needed. -/
theorem hasOrder_of_pure_support {A : Matrix ι ι R} {b : ι → R} {p : ℕ}
    (pure : ∀ i, b i ≠ 0 → PureAt A i p)
    (quad : HasQuadratureOrder p b (clocks A)) :
    HasOrder p A b := by
  intro t ht
  have hdot : b ⬝ᵥ normalized A t = b ⬝ᵥ (clocks A) ^ ((t.order : ℕ) - 1) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : b i = 0
    · simp [h]
    · rw [pure i h t ht, Pi.pow_apply]
  have hpos := t.order.pos
  have hm := quad ((t.order : ℕ) - 1) (by omega)
  have he : ((t.order : ℕ) - 1).succ = (t.order : ℕ) := by omega
  rw [he, ← hdot, normalized, dotProduct_smul] at hm
  simpa only [factorial, PNat.mul_coe, Nat.cast_mul, smul_eq_mul, mul_assoc] using hm

/-- Setting the next scalar moment to zero fails its cleared bush even
if the next order is not a unit. -/
theorem not_hasOrder_succ_of_next_moment_zero [Nontrivial R]
    {A : Matrix ι ι R} {b : ι → R} {p : ℕ}
    (next : b ⬝ᵥ (clocks A) ^ p = 0) : ¬ HasOrder (p + 1) A b := by
  intro h
  have stop := h.hasQuadratureOrder p (Nat.lt_succ_self p)
  change (p.succ : R) * (b ⬝ᵥ (clocks A) ^ p) = 1 at stop
  rw [next, mul_zero] at stop
  exact zero_ne_one stop

end Output

section ScalarTables

variable {R : Type*} [CommRing R]

theorem isUnit_nat_of_factorial {p n : ℕ} (paid : IsUnit ((p.factorial : ℕ) : R))
    (hn : 0 < n) (h : n ≤ p) : IsUnit (n : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hn h)) paid

/-- A selected inverse of a unit, without a field structure. -/
noncomputable def paidInverse {r : R} (h : IsUnit r) : R :=
  h.exists_right_inv.choose

private theorem mul_paidInverse {r : R} (h : IsUnit r) : r * paidInverse h = 1 :=
  h.exists_right_inv.choose_spec

/-- Every pair of integer nodes in `0,...,n-1` has unit difference
when `n ≤ p+1` and `p!` is a unit. -/
theorem grid_separated {p n : ℕ} (paid : IsUnit ((p.factorial : ℕ) : R))
    (hn : n ≤ p + 1) (i j : Fin n) (hij : i < j) :
    IsUnit ((j.val : R) - (i.val : R)) := by
  have h : i.val < j.val := hij
  rw [← Nat.cast_sub h.le]
  exact isUnit_nat_of_factorial paid (by omega) (by have := j.isLt; omega)

private theorem unit_prod {ι : Type*} (s : Finset ι) (v : ι → R)
    (hv : ∀ i ∈ s, IsUnit (v i)) : IsUnit (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hv i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj)))

theorem unit_vandermonde {n : ℕ} (x : Fin n → R)
    (separated : ∀ i j, i < j → IsUnit (x j - x i)) :
    IsUnit (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  apply unit_prod
  intro i _
  exact unit_prod _ _ (fun j hj => separated i j (Finset.mem_Ioi.mp hj))

/-- Column `j` contains the coefficients of the `j`th cardinal
polynomial. We only use the nonsingular inverse on a unit determinant. -/
noncomputable def cardinalTable {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.vandermonde x)⁻¹

theorem cardinalTable_eval {n : ℕ} (x : Fin n → R)
    (separated : ∀ i j, i < j → IsUnit (x j - x i)) :
    Matrix.vandermonde x * cardinalTable x = 1 :=
  Matrix.mul_nonsing_inv _ (unit_vandermonde x separated)

/-- The row of cardinal readouts for a prescribed monomial functional. -/
noncomputable def cardinalRead {n : ℕ} (x m : Fin n → R) : Fin n → R :=
  m ᵥ* cardinalTable x

theorem cardinalRead_moment {n : ℕ} (x m : Fin n → R)
    (separated : ∀ i j, i < j → IsUnit (x j - x i)) (k : Fin n) :
    (∑ j, cardinalRead x m j * x j ^ k.val) = m k := by
  have h : cardinalRead x m ᵥ* Matrix.vandermonde x = m := by
    rw [cardinalRead, Matrix.vecMul_vecMul, cardinalTable,
      Matrix.nonsing_inv_mul _ (unit_vandermonde x separated), Matrix.vecMul_one]
  simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] using congrFun h k

/-- The paid integral functional on the powers through degree `d-1`. -/
noncomputable def primitiveRead {p d : ℕ}
    (paid : IsUnit ((p.factorial : ℕ) : R)) (hd : d ≤ p) (x : R) (k : Fin d) : R :=
  paidInverse (isUnit_nat_of_factorial paid (Nat.succ_pos k.val) (by have := k.isLt; omega)) *
    x ^ (k.val + 1)

private theorem mul_primitiveRead {p d : ℕ}
    (paid : IsUnit ((p.factorial : ℕ) : R)) (hd : d ≤ p) (x : R) (k : Fin d) :
    ((k.val + 1 : ℕ) : R) * primitiveRead paid hd x k = x ^ (k.val + 1) := by
  rw [primitiveRead, ← mul_assoc, mul_paidInverse, one_mul]

end ScalarTables

section Blocks

variable {R : Type*} [CommRing R] {s n : ℕ}

/-- A physical block of new stages, with no change to the old rows and
only the common diagonal within the new block. -/
def appendRows (A : Matrix (Fin s) (Fin s) R) (U : Matrix (Fin n) (Fin s) R)
    (γ : R) : Matrix (Fin (s + n)) (Fin (s + n)) R := fun i =>
  Fin.addCases (fun k => Fin.addCases (A k) (fun _ => 0))
    (fun k => Fin.addCases (U k) (fun j => if k = j then γ else 0)) i

private theorem appendRows_old_action (A : Matrix (Fin s) (Fin s) R)
    (U : Matrix (Fin n) (Fin s) R) (γ : R) (v : Fin (s + n) → R) :
    (fun i => (appendRows A U γ *ᵥ v) (Fin.castAdd n i)) =
      A *ᵥ fun i => v (Fin.castAdd n i) := by
  funext i
  simp [appendRows, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

private theorem appendRows_new_action (A : Matrix (Fin s) (Fin s) R)
    (U : Matrix (Fin n) (Fin s) R) (γ : R) (v : Fin (s + n) → R) (i : Fin n) :
    (appendRows A U γ *ᵥ v) (Fin.natAdd s i) =
      γ * v (Fin.natAdd s i) + ∑ j, U i j * v (Fin.castAdd n j) := by
  simp [appendRows, Matrix.mulVec, dotProduct, Fin.sum_univ_add, ite_mul, add_comm]

private theorem appendRows_lower (A : Matrix (Fin s) (Fin s) R)
    (U : Matrix (Fin n) (Fin s) R) (γ : R)
    (lower : ∀ i j, i < j → A i j = 0) :
    ∀ i j, i < j → appendRows A U γ i j = 0 := by
  intro i j
  refine Fin.addCases (motive := fun i => i < j → appendRows A U γ i j = 0) ?_ ?_ i
  · intro a
    refine Fin.addCases (motive := fun j => Fin.castAdd n a < j →
      appendRows A U γ (Fin.castAdd n a) j = 0) ?_ ?_ j
    · intro b h
      simpa [appendRows] using lower a b (show a < b from h)
    · intro b _
      simp [appendRows]
  · intro a
    refine Fin.addCases (motive := fun j => Fin.natAdd s a < j →
      appendRows A U γ (Fin.natAdd s a) j = 0) ?_ ?_ j
    · intro b h
      change s + a.val < b.val at h
      have := b.isLt
      omega
    · intro b h
      have hab : a < b := (Fin.natAdd_lt_natAdd_iff s).mp h
      simp [appendRows, ne_of_lt hab]

private theorem appendRows_diagonal (A : Matrix (Fin s) (Fin s) R)
    (U : Matrix (Fin n) (Fin s) R) (γ : R)
    (diag : ∀ i, A i i = γ) : ∀ i, appendRows A U γ i i = γ := by
  intro i
  refine Fin.addCases (motive := fun i => appendRows A U γ i i = γ) ?_ ?_ i
  · intro a
    simpa [appendRows] using diag a
  · intro a
    simp [appendRows]

private theorem appendRows_old_normalized (A : Matrix (Fin s) (Fin s) R)
    (U : Matrix (Fin n) (Fin s) R) (γ : R) (t : FiniteRootedTree) :
    (fun i => normalized (appendRows A U γ) t (Fin.castAdd n i)) = normalized A t := by
  induction t with
  | leaf => simp [normalized_leaf]; rfl
  | butcherProduct t u ht hu =>
    rw [normalized_join, normalized_join]
    change (fun i => normalized (appendRows A U γ) t (Fin.castAdd n i)) *
      ((u.order : R) •
        (fun i => (appendRows A U γ *ᵥ normalized (appendRows A U γ) u) (Fin.castAdd n i))) = _
    rw [appendRows_old_action, ht, hu]

private theorem appendRows_old_clock (A : Matrix (Fin s) (Fin s) R)
    (U : Matrix (Fin n) (Fin s) R) (γ : R) (i : Fin s) :
    clocks (appendRows A U γ) (Fin.castAdd n i) = clocks A i :=
  congrFun (appendRows_old_action A U γ 1) i

private theorem appendRows_old_pure {A : Matrix (Fin s) (Fin s) R}
    {i : Fin s} {d : ℕ} (h : PureAt A i d) (U : Matrix (Fin n) (Fin s) R) (γ : R) :
    PureAt (appendRows A U γ) (Fin.castAdd n i) d := by
  intro t ht
  rw [appendRows_old_clock]
  exact (congrFun (appendRows_old_normalized A U γ t) i).trans (h t ht)

/-- A chronological append preserves the lower triangle and the old
common diagonal. No structural hypothesis on the new old-stage feed
is needed. -/
theorem appendRows_chronological (A : Matrix (Fin s) (Fin s) R)
    (U : Matrix (Fin n) (Fin s) R) (γ : R)
    (lower : A.IsLowerTriangular) (diag : ∀ i, A i i = γ) :
    (appendRows A U γ).IsLowerTriangular ∧ ∀ i, appendRows A U γ i i = γ :=
  ⟨fun i j h => appendRows_lower A U γ (fun _ _ h => lower h) i j h,
    appendRows_diagonal A U γ diag⟩

/-- Put a row of taps on the selected earlier stages. They need not be all
old stages, and the remaining old stages have zero taps. -/
def onStages {d : ℕ} (stage : Fin d → Fin s) (v : Fin d → R) (k : Fin s) : R :=
  ∑ j, if stage j = k then v j else 0

private theorem onStages_action {d : ℕ} (stage : Fin d → Fin s) (v : Fin d → R)
    (f : Fin s → R) :
    (∑ k, onStages stage v k * f k) = ∑ j, v j * f (stage j) := by
  simp only [onStages, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Blocks

section Layer

variable {R : Type*} [CommRing R] {s d n p : ℕ}

/-- The literal strict predecessor feed for all new stages. The two
cardinal readouts are computed from the same old nodal inverse. -/
noncomputable def staircaseFeed (A : Matrix (Fin s) (Fin s) R) (stage : Fin d → Fin s)
    (x : Fin n → R) (γ : R) (paid : IsUnit ((p.factorial : ℕ) : R)) (hd : d ≤ p) :
    Matrix (Fin n) (Fin s) R := fun i =>
  let v := fun k => clocks A (stage k)
  onStages stage (fun j =>
    cardinalRead v (primitiveRead paid hd (x i)) j -
      γ * cardinalRead v (fun k => x i ^ k.val) j)

theorem append_pure_layer (A : Matrix (Fin s) (Fin s) R) (stage : Fin d → Fin s)
    (x : Fin n → R) (γ : R) (paid : IsUnit ((p.factorial : ℕ) : R)) (hd : d ≤ p)
    (positive : 0 < d) (prev : ∀ j, PureAt A (stage j) d)
    (separated : ∀ j k, j < k → IsUnit (clocks A (stage k) - clocks A (stage j))) :
    let B := appendRows A (staircaseFeed A stage x γ paid hd) γ
    ∀ i, clocks B (Fin.natAdd s i) = x i ∧ PureAt B (Fin.natAdd s i) (d + 1) := by
  dsimp only
  intro i
  let U := staircaseFeed A stage x γ paid hd
  let B := appendRows A U γ
  let v := fun j => clocks A (stage j)
  change clocks B (Fin.natAdd s i) = x i ∧ PureAt B (Fin.natAdd s i) (d + 1)
  have hc (j : Fin d) : clocks B (Fin.castAdd n (stage j)) = v j :=
    appendRows_old_clock A U γ (stage j)
  refine pureAt_of_interpolation (d := d + 1) (by omega)
    (fun j => Fin.castAdd n (stage j)) (cardinalRead v (fun k => x i ^ k.val))
    (cardinalRead v (primitiveRead paid hd (x i))) γ (x i) ?_ ?_ ?_ ?_
  · intro z
    change (appendRows A U γ *ᵥ z) (Fin.natAdd s i) = _
    rw [appendRows_new_action]
    exact congrArg (γ * z (Fin.natAdd s i) + ·)
      (onStages_action stage (fun j =>
        cardinalRead v (primitiveRead paid hd (x i)) j -
          γ * cardinalRead v (fun k => x i ^ k.val) j) (fun j => z (Fin.castAdd n j)))
  · intro j
    have hj := appendRows_old_pure (prev j) U γ
    simpa only [Nat.add_sub_cancel] using hj
  · intro k hk
    simp_rw [hc]
    exact cardinalRead_moment v _ separated ⟨k, by omega⟩
  · intro k hk
    simp_rw [hc]
    rw [show (∑ j, cardinalRead v (primitiveRead paid hd (x i)) j * v j ^ k) =
      primitiveRead paid hd (x i) ⟨k, by omega⟩ from
      cardinalRead_moment v _ separated ⟨k, by omega⟩]
    exact mul_primitiveRead paid hd (x i) ⟨k, by omega⟩

/-- Apply the old coefficient decoder to the cleared primitive read
minus the common diagonal read, independently at each new clock. -/
noncomputable def decodedProbeFeed {q : ℕ} (paid : IsUnit (p.factorial : R)) (width : q+1≤p)
    (D : Matrix (Fin (q+1)) (Fin s) R) (x : Fin n → R) (γ : R) :
    Matrix (Fin n) (Fin s) R :=
  Matrix.of (fun i k => primitiveRead paid width (x i) k - γ * x i ^ k.val) * D

/-- Turn a decoder of the actual old columns into physical stages one
grade purer. No individual old stage or pair of requested clocks is
assumed pure or separated. Each new stage depends only on the old
block and its own diagonal. -/
theorem appendRows_pure_of_decoder {q : ℕ}
    (paid : IsUnit (p.factorial : R)) (width : q+1≤p)
    (A : Matrix (Fin s) (Fin s) R) (D : Matrix (Fin (q+1)) (Fin s) R)
    (decode : ∀ (t : FiniteRootedTree) (ht : (t.order : ℕ)≤q+1),
      D *ᵥ normalized A t = Pi.single ⟨(t.order : ℕ)-1, by have := t.order.pos; omega⟩ 1)
    (x : Fin n → R) (γ : R) :
    let B := appendRows A (decodedProbeFeed paid width D x γ) γ
    ∀ i, clocks B (Fin.natAdd s i) = x i ∧ PureAt B (Fin.natAdd s i) (q+2) := by
  dsimp only
  let U := decodedProbeFeed paid width D x γ
  intro i
  apply pureAt_of_cleared_action (by omega) (x i)
  intro t ht own
  have hlow : (t.order : ℕ)≤q+1 := by omega
  let k : Fin (q+1) := ⟨(t.order : ℕ)-1, by have := t.order.pos; omega⟩
  have read : (U *ᵥ normalized A t) i = primitiveRead paid width (x i) k - γ * x i ^ k.val := by
    change ((Matrix.of _ * D) *ᵥ normalized A t) i = _
    rw [← Matrix.mulVec_mulVec, decode t hlow, Matrix.mulVec_single_one]
    rfl
  rw [appendRows_new_action]
  change ((t.order : ℕ) : R) *
      (γ * normalized (appendRows A U γ) t (Fin.natAdd s i) +
        (U *ᵥ fun j => normalized (appendRows A U γ) t (Fin.castAdd n j)) i) = _
  rw [own, appendRows_old_normalized, read]
  change ((t.order : ℕ) : R) *
      (γ * x i ^ k.val + (primitiveRead paid width (x i) k - γ * x i ^ k.val)) = _
  rw [add_comm (γ * x i ^ k.val), sub_add_cancel]
  have km : k.val+1=(t.order : ℕ) := by dsimp [k]; have := t.order.pos; omega
  simpa only [km] using mul_primitiveRead paid width (x i) k

end Layer

section ChronologicalConstruction

variable {R : Type*} [CommRing R]

/-- Number of stages in the unfinished staircase ending with a layer of
`d` rows (the final extra output clock is not yet counted). -/
def triangleWidth : ℕ → ℕ
  | 0 => 0
  | d + 1 => triangleWidth d + (d + 1)

private theorem twice_triangleWidth (d : ℕ) : 2 * triangleWidth d = d * (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [triangleWidth, Nat.mul_add, ih]
    ring

theorem triangleWidth_eq (d : ℕ) : triangleWidth d = d * (d + 1) / 2 := by
  rw [← twice_triangleWidth, Nat.mul_div_cancel_left _ (by omega)]

private structure OpenStaircase (R : Type*) [CommRing R] (s d : ℕ) (γ : R) where
  A : Matrix (Fin s) (Fin s) R
  stage : Fin d → Fin s
  lower : ∀ i j, i < j → A i j = 0
  diagonal : ∀ i, A i i = γ
  pure : ∀ j, PureAt A (stage j) d
  separated : ∀ j k, j < k → IsUnit (clocks A (stage k) - clocks A (stage j))

private theorem pureAt_one (A : Matrix (Fin s) (Fin s) R) (i : Fin s) :
    PureAt A i 1 := by
  intro t ht
  cases t with
  | leaf => simp [normalized_leaf]
  | butcherProduct t u =>
    have htpos := t.order.pos
    have hupos := u.order.pos
    simp only [order, PNat.add_coe] at ht
    omega

private def seed (γ : R) : OpenStaircase R 1 1 γ where
  A := fun _ _ => γ
  stage := id
  lower := by intro i j h; have := i.isLt; have := j.isLt; change i.val < j.val at h; omega
  diagonal := by intro i; rfl
  pure := fun i => pureAt_one _ i
  separated := by
    intro i j h
    have := i.isLt
    have := j.isLt
    change i.val < j.val at h
    omega

private noncomputable def buildPrefix {p : ℕ} (paid : IsUnit ((p.factorial : ℕ) : R))
    (γ : R) (d : ℕ) (positive : 0 < d) (hd : d ≤ p) :
    OpenStaircase R (triangleWidth d) d γ := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst d
      exact seed γ
    · let old := ih (Nat.pos_of_ne_zero hd0) (by omega)
      let x : Fin (d + 1) → R := fun i => i.val
      let U := staircaseFeed old.A old.stage x γ paid (by omega)
      let B := appendRows old.A U γ
      have new := append_pure_layer old.A old.stage x γ paid (by omega)
        (Nat.pos_of_ne_zero hd0) old.pure old.separated
      refine {
        A := B
        stage := Fin.natAdd (triangleWidth d)
        lower := appendRows_lower old.A U γ old.lower
        diagonal := appendRows_diagonal old.A U γ old.diagonal
        pure := fun i => (new i).2
        separated := ?_ }
      intro i j hij
      change IsUnit (clocks B (Fin.natAdd _ j) - clocks B (Fin.natAdd _ i))
      rw [(new j).1, (new i).1]
      exact grid_separated paid (by omega) i j hij

private def lastWeights {s n : ℕ} (w : Fin n → R) : Fin (s + n) → R :=
  Fin.addCases (fun _ => 0) w

private theorem lastWeights_moment {s n : ℕ} (B : Matrix (Fin (s + n)) (Fin (s + n)) R)
    (w x : Fin n → R) (clock : ∀ i, clocks B (Fin.natAdd s i) = x i) (k : ℕ) :
    lastWeights (s := s) w ⬝ᵥ (clocks B) ^ k = ∑ i, w i * x i ^ k := by
  simp [lastWeights, dotProduct, Fin.sum_univ_add, clock]

private theorem lastWeights_pure {s n p : ℕ} (B : Matrix (Fin (s + n)) (Fin (s + n)) R)
    (w : Fin n → R) (pure : ∀ i, PureAt B (Fin.natAdd s i) p) :
    ∀ i, lastWeights (s := s) w i ≠ 0 → PureAt B i p := by
  intro i
  refine Fin.addCases (motive := fun j => lastWeights (s := s) w j ≠ 0 → PureAt B j p)
    ?_ ?_ i
  · intro j h
    exact (h (by simp [lastWeights])).elim
  · intro j _
    exact pure j

private noncomputable def outputMoments {p : ℕ}
    (paid : IsUnit ((p.factorial : ℕ) : R)) (k : Fin (p + 1)) : R :=
  if h : k.val < p then
    paidInverse (isUnit_nat_of_factorial paid (Nat.succ_pos k.val) (by omega))
  else 0

private theorem exactOrder_final_grid [Nontrivial R] {p s : ℕ}
    (paid : IsUnit ((p.factorial : ℕ) : R))
    (B : Matrix (Fin (s + (p + 1))) (Fin (s + (p + 1))) R)
    (clock : ∀ i : Fin (p + 1), clocks B (Fin.natAdd s i) = (i.val : R))
    (pure : ∀ i : Fin (p + 1), PureAt B (Fin.natAdd s i) p) :
    ∃ b, HasOrder p B b ∧ ¬ HasOrder (p + 1) B b := by
  let x : Fin (p + 1) → R := fun i => i.val
  let m := outputMoments paid
  let w := cardinalRead x m
  let b := lastWeights (s := s) w
  have hmoment (k : Fin (p + 1)) : b ⬝ᵥ (clocks B) ^ k.val = m k := by
    rw [lastWeights_moment B w x clock]
    exact cardinalRead_moment x m (grid_separated paid (Nat.le_refl _)) k
  have quad : HasQuadratureOrder p b (clocks B) := by
    intro k hk
    rw [show b ⬝ᵥ (clocks B) ^ k = m ⟨k, by omega⟩ from hmoment ⟨k, by omega⟩]
    simp [m, outputMoments, hk, mul_paidInverse, Nat.succ_eq_add_one]
  have next : b ⬝ᵥ (clocks B) ^ p = 0 := by
    rw [show b ⬝ᵥ (clocks B) ^ p = m ⟨p, Nat.lt_succ_self p⟩ from
      hmoment ⟨p, Nat.lt_succ_self p⟩]
    simp [m, outputMoments]
  exact ⟨b, hasOrder_of_pure_support (lastWeights_pure B w pure) quad,
    not_hasOrder_succ_of_next_moment_zero next⟩

private theorem staircase_from_prefix [Nontrivial R] {d : ℕ} (hd : 0 < d)
    (paid : IsUnit (((d + 1).factorial : ℕ) : R)) (γ : R) :
    ∃ (A : Matrix (Fin (triangleWidth d + (d + 2))) (Fin (triangleWidth d + (d + 2))) R)
      (b : Fin (triangleWidth d + (d + 2)) → R),
      (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = γ) ∧
      HasOrder (d + 1) A b ∧ ¬ HasOrder (d + 2) A b := by
  let old := buildPrefix paid γ d hd (by omega)
  let x : Fin (d + 2) → R := fun i => i.val
  let U := staircaseFeed old.A old.stage x γ paid (by omega)
  let B := appendRows old.A U γ
  have new := append_pure_layer old.A old.stage x γ paid (by omega)
    hd old.pure old.separated
  obtain ⟨b, ord, notOrd⟩ := exactOrder_final_grid paid B (fun i => (new i).1)
    (fun i => (new i).2)
  exact ⟨B, b, appendRows_lower old.A U γ old.lower,
    appendRows_diagonal old.A U γ old.diagonal, ord, notOrd⟩

private theorem staircase_at_one [Nontrivial R] (γ : R) :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (b : Fin 2 → R),
      (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = γ) ∧
      HasOrder 1 A b ∧ ¬ HasOrder 2 A b := by
  let old := seed γ
  let U : Matrix (Fin 1) (Fin 1) R := fun _ _ => -γ
  let B := appendRows old.A U γ
  let w : Fin 1 → R := fun _ => 1
  let x : Fin 1 → R := fun _ => 0
  let b := lastWeights (s := 1) w
  have hc (i : Fin 1) : clocks B (Fin.natAdd 1 i) = x i := by
    change (appendRows old.A U γ *ᵥ (1 : Fin 2 → R)) (Fin.natAdd 1 i) = 0
    rw [appendRows_new_action]
    simp [U]
  have hmoment (k : ℕ) : b ⬝ᵥ (clocks B) ^ k = (0 : R) ^ k := by
    change lastWeights w ⬝ᵥ (clocks B) ^ k = _
    rw [lastWeights_moment B w x hc]
    simp [w, x]
  have quad : HasQuadratureOrder 1 b (clocks B) := by
    intro k hk
    have h : k = 0 := by omega
    subst k
    rw [hmoment]
    simp
  have next : b ⬝ᵥ (clocks B) ^ 1 = 0 := by rw [hmoment, pow_one]
  exact ⟨B, b, appendRows_lower old.A U γ old.lower,
    appendRows_diagonal old.A U γ old.diagonal,
    hasOrder_of_pure_support (fun i _ => pureAt_one B i) quad,
    not_hasOrder_succ_of_next_moment_zero next⟩

/-- The literal all-ring interpolation staircase. The order equations and
the failing next bush are cleared. A nonzero `γ` makes it strict SDIRK;
the same construction with `γ = 0` has zero diagonal. -/
theorem exists_exactOrder [Nontrivial R] {p : ℕ} (positive : 0 < p)
    (paid : IsUnit ((p.factorial : ℕ) : R)) (γ : R) :
    ∃ (A : Matrix (Fin (p * (p + 1) / 2 + 1)) (Fin (p * (p + 1) / 2 + 1)) R)
      (b : Fin (p * (p + 1) / 2 + 1) → R),
      (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = γ) ∧
      HasOrder p A b ∧ ¬ HasOrder (p + 1) A b := by
  rw [← triangleWidth_eq]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  by_cases hd : d = 0
  · subst d
    exact staircase_at_one γ
  · have hcount : triangleWidth d.succ + 1 = triangleWidth d + (d + 2) := by
      change triangleWidth d + (d + 1) + 1 = triangleWidth d + (d + 2)
      omega
    rw [hcount]
    exact staircase_from_prefix (Nat.pos_of_ne_zero hd) paid γ

end ChronologicalConstruction

end RKResearch.Certified.SDIRKInterpolationLayer
