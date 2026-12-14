module

public import Mathlib.Algebra.BigOperators.Fin
import Init.Data.Array.Lemmas
import Init.Data.List.Range

@[expose] public section

/-! Observing indexed list folds and append-only power tables. The observed
update laws are the only assumptions; the stored values need not form a ring. -/
namespace RKResearch.Certified.ObservedIndexedFold

open scoped BigOperators

/-- Read a zip-indexed fold as a weighted sum in its original index order. -/
theorem observe_foldl_zipIdx {A E K : Type*} [AddCommMonoid K]
    (read : A → K) (step : A → E × ℕ → A) (term : E → ℕ → K)
    (pay : ∀ a v j, read (step a (v, j)) = read a + term v j)
    (fallback : E) (p : List E) (init : A) (offset : ℕ) :
    read ((p.zipIdx offset).foldl step init) =
      read init + ∑ i : Fin p.length, term (p.getD i.val fallback) (offset + i.val) := by
  induction p generalizing init offset with
  | nil => simp
  | cons v p ih =>
      rw [List.zipIdx_cons, List.foldl_cons, ih, pay, add_assoc]
      change _ = read init + ∑ i : Fin (p.length + 1),
        term ((v :: p).getD i.val fallback) (offset + i.val)
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero,
        List.getD_cons_zero, List.getD_cons_succ, Nat.add_comm,
        Nat.add_left_comm]

/-- An exact model of a table built by appending one successor value at a time. -/
def powerPrefix {A : Type*} (unit fallback : A) (next : A → A) (n : ℕ) : Array A :=
  (List.range n).foldl (fun a _ => a.push (next (a.getD (a.size - 1) fallback))) #[unit]

private theorem powerPrefix_succ {A : Type*} (unit fallback : A) (next : A → A) (n : ℕ) :
    powerPrefix unit fallback next (n + 1) =
      let a := powerPrefix unit fallback next n
      a.push (next (a.getD (a.size - 1) fallback)) := by
  simp only [powerPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Every bounded slot is read as a genuine power, without evaluating the table. -/
theorem observe_powerPrefix {A K : Type*} [Monoid K]
    (read : A → K) (unit fallback : A) (next : A → A) (z : K)
    (base : read unit = 1) (step : ∀ a, read (next a) = z * read a) (n : ℕ) :
    (powerPrefix unit fallback next n).size = n + 1 ∧
      ∀ j ≤ n, read ((powerPrefix unit fallback next n).getD j fallback) = z ^ j := by
  induction n with
  | zero =>
      refine ⟨Array.size_singleton, ?_⟩
      intro j hj
      rw [Nat.eq_zero_of_le_zero hj]
      change read ((#[unit] : Array A).getD 0 fallback) = z ^ 0
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_singleton,
        ite_eq_left (rfl : (0 : ℕ) = 0), Option.getD_some, base, pow_zero]
  | succ n ih =>
      let a := powerPrefix unit fallback next n
      let v := next (a.getD (a.size - 1) fallback)
      have hs : a.size = n + 1 := ih.1
      have happ : powerPrefix unit fallback next (n + 1) = a.push v :=
        powerPrefix_succ unit fallback next n
      refine ⟨by rw [happ, Array.size_push, hs], ?_⟩
      intro j hj
      rw [happ]
      by_cases old : j ≤ n
      · have hlt : j < a.size := by
          rw [hs]
          exact Nat.lt_succ_of_le old
        have hne : j ≠ a.size := Nat.ne_of_lt hlt
        have getOld : (a.push v).getD j fallback = a.getD j fallback := by
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, ite_eq_right hne]
        rw [getOld]
        exact ih.2 j old
      · have hnew : j = n + 1 :=
          Nat.le_antisymm hj (Nat.succ_le_of_lt (Nat.lt_of_not_ge old))
        rw [hnew]
        have getLast : (a.push v).getD (n + 1) fallback = v := by
          rw [← hs, Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
        rw [getLast]
        change read (next (a.getD (a.size - 1) fallback)) = z ^ (n + 1)
        rw [step, hs, Nat.add_sub_cancel, ih.2 n (Nat.le_refl _), pow_succ']

end RKResearch.Certified.ObservedIndexedFold
