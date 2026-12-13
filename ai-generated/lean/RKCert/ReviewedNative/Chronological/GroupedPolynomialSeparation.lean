module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Ring

@[expose] public section

/-! # Denominator-free polynomial separation of equal-clock fibers

Rows and columns are multiplied by the product of all *other* clock factors.
The off-diagonal pairing then separates into the two ordinary kernel
equations; in a diagonal pairing, evaluation at a clock isolates its
entire fiber. No division or distinction between coordinates at that
clock is needed. -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial
open scoped BigOperators

noncomputable section

variable {R : Type*} [CommRing R]

/-- One copy of the linear factor for each distinct clock in the set. -/
def clockProduct (S : Finset R) : R[X] := ∏ a ∈ S, (X - C a)

variable [DecidableEq R]

/-- The common clock product with the factor at `a` omitted. -/
def clockComplement (S : Finset R) (a : R) : R[X] :=
  ∏ b ∈ S.erase a, (X - C b)

theorem mul_clockComplement (S : Finset R) {a : R} (ha : a ∈ S) :
    (X - C a) * clockComplement S a = clockProduct S :=
  Finset.mul_prod_erase S (fun b => X - C b) ha

/-- The two-clock cancellation in the polynomial ring, without inverses. -/
theorem clockComplement_cancellation (S : Finset R) {a b : R}
    (ha : a ∈ S) (hb : b ∈ S) :
    clockComplement S a * C (a - b) * clockComplement S b =
      clockProduct S * (clockComplement S a - clockComplement S b) := by
  have h : C (a - b) = (X - C b) - (X - C a) := by
    rw [map_sub]
    ring
  rw [h]
  calc
    _ = ((X - C b) * clockComplement S b) * clockComplement S a -
        ((X - C a) * clockComplement S a) * clockComplement S b := by ring
    _ = _ := by rw [mul_clockComplement S hb, mul_clockComplement S ha, mul_sub]

/-- The factor attached to a different clock vanishes at `a`. -/
theorem clockComplement_eval_off (S : Finset R) {a b : R}
    (ha : a ∈ S) (hne : a ≠ b) :
    (clockComplement S b).eval a = 0 := by
  rw [clockComplement, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, ha⟩) ?_
  rw [eval_sub, eval_X, eval_C, sub_self]

/-- At its own clock, the omitted-factor product is nonzero in a domain. -/
theorem clockComplement_eval_self_ne_zero [IsDomain R] (S : Finset R) (a : R) :
    (clockComplement S a).eval a ≠ 0 := by
  rw [clockComplement, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro b hb
  simpa only [eval_sub, eval_X, eval_C, sub_ne_zero] using
    (Finset.mem_erase.mp hb).1.symm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Evaluate the commutator contribution to a grouped row/column entry. -/
def groupedCommutator
    (S : Finset R) (x : ι → R) (y : κ → R) (l : ι → R) (t : ι → κ → R) (r : κ → R) :
    R[X] :=
  ∑ i, ∑ j, C (l i * t i j * r j) *
    (clockComplement S (x i) * C (x i - y j) * clockComplement S (y j))

/-- Each term after separation is killed by the matching unweighted kernel. -/
theorem groupedCommutator_eq_zero_on_support
    (S : Finset R) (x : ι → R) (y : κ → R) (l : ι → R) (t : ι → κ → R) (r : κ → R)
    (hx : ∀ i, x i ∈ S) (hy : ∀ j, y j ∈ S)
    (hl : ∀ j, r j ≠ 0 → ∑ i, l i * t i j = 0)
    (hr : ∀ i, l i ≠ 0 → ∑ j, t i j * r j = 0) :
    groupedCommutator S x y l t r = 0 := by
  have h₁ (i : ι) :
      (∑ j, C (l i * t i j * r j) *
        (clockProduct S * clockComplement S (x i))) = 0 := by
    by_cases hi : l i = 0
    · simp [hi]
    · simp_rw [mul_assoc (l i), map_mul C (l i)]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, hr i hi]
      simp
  have h₂ (j : κ) :
      (∑ i, C (l i * t i j * r j) *
        (clockProduct S * clockComplement S (y j))) = 0 := by
    by_cases hj : r j = 0
    · simp [hj]
    · simp_rw [map_mul C _ (r j)]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, hl j hj]
      simp
  unfold groupedCommutator
  simp_rw [clockComplement_cancellation S (hx _) (hy _), mul_sub, Finset.sum_sub_distrib]
  rw [show (∑ i, ∑ j, C (l i * t i j * r j) *
      (clockProduct S * clockComplement S (y j))) = 0 by
      rw [Finset.sum_comm]
      simp only [h₂, Finset.sum_const_zero]]
  simp only [h₁, Finset.sum_const_zero, sub_zero]

/-- Unconditional left/right kernel equations are a special case. -/
theorem groupedCommutator_eq_zero
    (S : Finset R) (x : ι → R) (y : κ → R) (l : ι → R) (t : ι → κ → R) (r : κ → R)
    (hx : ∀ i, x i ∈ S) (hy : ∀ j, y j ∈ S)
    (hl : ∀ j, ∑ i, l i * t i j = 0)
    (hr : ∀ i, ∑ j, t i j * r j = 0) :
    groupedCommutator S x y l t r = 0 :=
  groupedCommutator_eq_zero_on_support S x y l t r hx hy (fun j _ => hl j)
    (fun i _ => hr i)

/-- The identity and commutator contributions to a grouped diagonal entry. -/
def groupedDiagonal
    (S : Finset R) (x l : ι → R) (t : ι → ι → R) (r : ι → R) : R[X] :=
  (∑ i, C (l i * r i) * clockComplement S (x i) ^ 2) +
    groupedCommutator S x x l t r

/-- At any clock, the entire commutator contribution vanishes, even on repeats. -/
theorem groupedCommutator_eval_zero
    (S : Finset R) (x : ι → R) (y : κ → R) (l : ι → R) (t : ι → κ → R) (r : κ → R)
    {a : R} (ha : a ∈ S) :
    (groupedCommutator S x y l t r).eval a = 0 := by
  change (evalRingHom a) _ = 0
  unfold groupedCommutator
  simp only [map_sum, map_mul, coe_evalRingHom, eval_C]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : a = x i
  · by_cases hj : a = y j
    · simp [← hi, ← hj]
    · rw [clockComplement_eval_off S ha hj, mul_zero, mul_zero]
  · rw [clockComplement_eval_off S ha hi, zero_mul, zero_mul, mul_zero]

/-- Evaluating a grouped diagonal entry isolates the ordinary pairing on one fiber. -/
theorem groupedDiagonal_eval
    (S : Finset R) (x l : ι → R) (t : ι → ι → R) (r : ι → R)
    {a : R} (ha : a ∈ S) :
    (groupedDiagonal S x l t r).eval a =
      (clockComplement S a).eval a ^ 2 * ∑ i ∈ Finset.univ with x i = a, l i * r i := by
  unfold groupedDiagonal
  rw [eval_add, groupedCommutator_eval_zero S x x l t r ha, add_zero]
  change (evalRingHom a) _ = _
  rw [map_sum, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x i = a
  · simp [hi, mul_comm]
  · simp [hi, clockComplement_eval_off S ha (Ne.symm hi)]

/-- A single nonzero fiber pairing is enough to certify a nonzero polynomial. -/
theorem groupedDiagonal_ne_zero_of_fiber [IsDomain R]
    (S : Finset R) (x l : ι → R) (t : ι → ι → R) (r : ι → R)
    {a : R} (ha : a ∈ S) (hp : (∑ i ∈ Finset.univ with x i = a, l i * r i) ≠ 0) :
    groupedDiagonal S x l t r ≠ 0 := by
  intro h
  have he := groupedDiagonal_eval S x l t r ha
  rw [h, eval_zero] at he
  exact (mul_ne_zero (pow_ne_zero 2 (clockComplement_eval_self_ne_zero S a)) hp) he.symm

/-- A nonzero ordinary pairing has a witnessing fiber in any set of its clocks. -/
theorem groupedDiagonal_ne_zero [IsDomain R]
    (S : Finset R) (x l : ι → R) (t : ι → ι → R) (r : ι → R)
    (hx : ∀ i, x i ∈ S) (hp : (∑ i, l i * r i) ≠ 0) :
    groupedDiagonal S x l t r ≠ 0 := by
  classical
  have h' : ∃ a ∈ S, (∑ i ∈ Finset.univ with x i = a, l i * r i) ≠ 0 := by
    by_contra! h
    apply hp
    rw [← Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ Finset.univ) => hx i)
      (fun i => l i * r i)]
    exact Finset.sum_eq_zero h
  obtain ⟨a, ha, h⟩ := h'
  exact groupedDiagonal_ne_zero_of_fiber S x l t r ha h

/-- Scale a vector into the polynomial ring, using its clock at each coordinate. -/
def clockScaleVector (S : Finset R) (x u : ι → R) : ι → R[X] :=
  fun i => C (u i) * clockComplement S (x i)

/-- The matrix displacement pairing is the scalar grouped expression. -/
theorem groupedDisplacement_pair
    [DecidableEq ι] (S : Finset R) (x l : ι → R) (t : Matrix ι ι R) (r : ι → R) :
    dotProduct (clockScaleVector S x l)
      (((1 + Matrix.diagonal x * t - t * Matrix.diagonal x).map C).mulVec
        (clockScaleVector S x r)) = groupedDiagonal S x l t r := by
  have normal (i j : ι) :
      C (l i) * clockComplement S (x i) *
          (C ((1 : Matrix ι ι R) i j + x i * t i j - t i j * x j) *
            (C (r j) * clockComplement S (x j))) =
        (if i = j then C (l i * r i) * clockComplement S (x i) ^ 2 else 0) +
          C (l i * t i j * r j) *
            (clockComplement S (x i) * C (x i - x j) * clockComplement S (x j)) := by
    by_cases hij : i = j
    · subst j
      simp
      ring
    · simp [hij, map_sub]
      ring
  simp only [clockScaleVector, Matrix.mulVec_apply, dotProduct, Matrix.row,
    Finset.mul_sum, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, normal, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, groupedDiagonal, groupedCommutator]

/-- Disjoint supports remove the identity term; the two restricted kernels
remove the remaining polynomial pairing. -/
theorem groupedDiagonal_eq_zero_of_disjoint
    (S : Finset R) (x l : ι → R) (t : ι → ι → R) (r : ι → R)
    (hx : ∀ i, x i ∈ S) (hdis : ∀ i, l i * r i = 0)
    (hl : ∀ j, r j ≠ 0 → ∑ i, l i * t i j = 0)
    (hr : ∀ i, l i ≠ 0 → ∑ j, t i j * r j = 0) :
    groupedDiagonal S x l t r = 0 := by
  unfold groupedDiagonal
  rw [groupedCommutator_eq_zero_on_support S x x l t r hx hx hl hr]
  simp [hdis]

/-- Pairwise disjoint supports and their opposing kernel equations give a
polynomial compression with zero upper entries and nonzero diagonals. -/
theorem exists_groupedDisplacement_separation
    [IsDomain R] [DecidableEq ι] {β : Type*} [LT β]
    (x : ι → R) (t : Matrix ι ι R) (l r : β → ι → R)
    (hp : ∀ a, (∑ i, l a i * r a i) ≠ 0)
    (hdis : ∀ a b, a < b → ∀ i, l a i * r b i = 0)
    (hl : ∀ a b, a < b → ∀ j, r b j ≠ 0 → ∑ i, l a i * t i j = 0)
    (hr : ∀ a b, a < b → ∀ i, l a i ≠ 0 → ∑ j, t i j * r b j = 0) :
    ∃ (U : Matrix β ι R[X]) (V : Matrix ι β R[X]),
      (∀ a b, a < b → (U * (1 + Matrix.diagonal x * t - t * Matrix.diagonal x).map C * V)
        a b = 0) ∧
      ∀ a, (U * (1 + Matrix.diagonal x * t - t * Matrix.diagonal x).map C * V) a a ≠ 0 := by
  let S : Finset R := Finset.univ.image x
  have hx (i : ι) : x i ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ i)
  let U : Matrix β ι R[X] := fun a i => clockScaleVector S x (l a) i
  let V : Matrix ι β R[X] := fun i a => clockScaleVector S x (r a) i
  have hentry (a b : β) :
      (U * (1 + Matrix.diagonal x * t - t * Matrix.diagonal x).map C * V) a b =
        groupedDiagonal S x (l a) t (r b) := by
    rw [← groupedDisplacement_pair S x (l a) t (r b), Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
  refine ⟨U, V, ?_, ?_⟩
  · intro a b hab
    rw [hentry]
    exact groupedDiagonal_eq_zero_of_disjoint S x (l a) t (r b) hx
      (hdis a b hab) (hl a b hab) (hr a b hab)
  · intro a
    rw [hentry]
    exact groupedDiagonal_ne_zero S x (l a) t (r a) hx (hp a)

end

end RKResearch.Certified.Graded.Chronological
