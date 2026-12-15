module

public import RKCert.ReviewedNative.FiniteCauchy
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A single reflected primitive separates two scalar models

The coefficients of both models are in powers of the reflected clock.
Only the casts from 1 through the order budget need be nonzero. -/

namespace RKResearch.Certified.Graded.Chronological
open scoped BigOperators

variable {K : Type*} [Field K] {p h ℓ L t : ℕ}

/-- Nonzero casts through p preserve distinctness of labels in [0,p],
even when the field has positive characteristic. -/
theorem paid_natCast_injective {ι : Type*}
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (z : ι → ℕ) (hz : Function.Injective z) (small : ∀ i, z i ≤ p) :
    Function.Injective (fun i => (z i : K)) := by
  have apart (l r : ℕ) (lt : l < r) (hr : r ≤ p) : (l : K) ≠ (r : K) := by
    intro eq
    have unit := nz (r - l) (by omega) (by omega)
    exact unit (by rw [Nat.cast_sub lt.le, eq, sub_self])
  intro i j eq
  rcases lt_trichotomy (z i) (z j) with lt | e | gt
  · exact (apart _ _ lt (small j) eq).elim
  · exact hz e
  · exact (apart _ _ gt (small i) eq.symm).elim

/-- Natural row and column labels need not form consecutive intervals. -/
private theorem paid_cauchy {n : ℕ}
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (x y : Fin n → ℕ) (hx : Function.Injective x) (hy : Function.Injective y)
    (pay : ∀ i j, x i + y j + 1 ≤ p) (a : Fin n → K)
    (test : ∀ i, (∑ j, a j / ((x i + y j + 1 : ℕ) : K)) = 0) :
    ∀ j, a j = 0 := by
  apply cauchy_kernel (fun i => (x i : K)) (fun j => (y j : K) + 1) a
  · exact paid_natCast_injective nz x hx (fun i => by have := pay i i; omega)
  · exact fun i j e => paid_natCast_injective nz y hy
      (fun k => by have := pay k k; omega) (add_right_cancel e)
  · intro i j
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      nz (x i + y j + 1) (by omega) (pay i j)
  · intro i
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using test i

/-- Natural-label Cauchy tests plus a mass row, with only the indicated
finite range of characteristic exclusions. With no reciprocal rows,
the single coefficient is read directly by the mass equation. -/
theorem paid_cauchy_with_ones {n : ℕ}
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (x : Fin n → ℕ) (y : Fin (n+1) → ℕ) (hx : Function.Injective x)
    (hy : Function.Injective y) (pay : ∀ i j, x i + y j + 1 ≤ p)
    (a : Fin (n+1) → K) (mass : (∑ j, a j) = 0)
    (test : ∀ i, (∑ j, a j / ((x i + y j + 1 : ℕ) : K)) = 0) :
    ∀ j, a j = 0 := by
  cases n with
  | zero =>
    change (∑ j : Fin 1, a j) = 0 at mass
    intro j
    rw [Fin.eq_zero j]
    simpa only [Fin.sum_univ_one] using mass
  | succ n =>
    refine cauchy_kernel_with_ones (fun i => (x i : K)) (fun j => (y j : K) + 1)
      a ?_ ?_ ?_ mass ?_
    · exact paid_natCast_injective nz x hx (fun i => by have := pay i 0; omega)
    · exact fun i j e => paid_natCast_injective nz y hy (fun k => by have := pay 0 k; omega)
        (add_right_cancel e)
    · intro i j
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        nz (x i + y j + 1) (by omega) (pay i j)
    · intro i
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using test i

/-- Moment against the d-th reflected clock monomial for a polynomial
already expressed in the basis of reflected powers. -/
def reflectedMoment (u : Fin (h+1) → K) (d : ℕ) : K :=
  ∑ k, u k / ((d + k.val + 1 : ℕ) : K)

/-- Vanishing at the unreflected origin gives the sum of the reflected
coefficients. This replaces the missing moment when the opposite model
has a single term. The displayed bound covers every denominator. -/
theorem reflected_moments_zero_of_anchor {d : ℕ}
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (pay : d + 2*h ≤ p) (u : Fin (h+1) → K) (origin : (∑ k, u k) = 0)
    (test : ∀ i : Fin h, reflectedMoment u (d + i.val) = 0) : u = 0 := by
  refine funext (paid_cauchy_with_ones nz (fun i : Fin h => d + i.val)
    (fun j : Fin (h+1) => j.val) ?_ Fin.val_injective ?_ u origin test)
  · intro i j eq
    exact Fin.ext (Nat.add_left_cancel eq)
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- At fixed total clock degree n, the first t splittings isolate every
moment with a nonzero multiplier. J enumerates the support, in any order. -/
theorem isolate_reflected_moments {n : ℕ}
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (J : Fin t → ℕ) (inj : Function.Injective J)
    (room : t ≤ n + 1) (pay : ∀ j, n + J j + 1 ≤ p)
    (w : Fin t → K) (live : ∀ j, w j ≠ 0) (M : ℕ → K)
    (test : ∀ b : ℕ, b ≤ n →
      (∑ j, w j / ((b + J j + 1 : ℕ) : K) * M (n + 1 + J j)) = 0) :
    ∀ j, M (n + 1 + J j) = 0 := by
  have zero := paid_cauchy nz (fun i : Fin t => i.val) J Fin.val_injective inj
    (fun i j => by have := i.isLt; have := pay j; omega)
    (fun j => w j * M (n + 1 + J j)) (by
      intro i
      simpa only [div_mul_eq_mul_div] using test i.val (by have := i.isLt; omega))
  exact fun j => (mul_eq_zero.mp (zero j)).resolve_left (live j)

/-- The mass row replaces one split: on t+1 live labels it suffices
to use the first t reciprocal tests. -/
theorem isolate_reflected_moments_with_ones {n : ℕ}
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (J : Fin (t+1) → ℕ) (inj : Function.Injective J)
    (room : t ≤ n + 1) (pay : ∀ j, n + J j + 1 ≤ p)
    (w : Fin (t+1) → K) (live : ∀ j, w j ≠ 0) (M : ℕ → K)
    (mass : (∑ j, w j * M (n + 1 + J j)) = 0)
    (test : ∀ b : ℕ, b ≤ n →
      (∑ j, w j / ((b + J j + 1 : ℕ) : K) * M (n + 1 + J j)) = 0) :
    ∀ j, M (n + 1 + J j) = 0 := by
  have zero := paid_cauchy_with_ones nz (fun i : Fin t => i.val) J Fin.val_injective inj
    (fun i j => by have := i.isLt; have := pay j; omega)
    (fun j => w j * M (n + 1 + J j)) mass (by
      intro i
      simpa only [div_mul_eq_mul_div] using test i.val (by have := i.isLt; omega))
  exact fun j => (mul_eq_zero.mp (zero j)).resolve_left (live j)

/-- The shifted intervals [first,last]+J j contribute distinct right
endpoints. The least interval supplies the remaining sites below all of
those endpoints, without ordering or disjointness of the intervals. -/
private theorem distinct_shifted_exponents {first last count : ℕ}
    (J : Fin t → ℕ) (inj : Function.Injective J)
    (pos : 0 < t) (start : first ≤ last) (room : count + first ≤ last + t) :
    ∃ x : Fin count → ℕ, Function.Injective x ∧
      ∀ i, ∃ (d : ℕ) (j : Fin t), first ≤ d ∧ d ≤ last ∧ x i = d + J j := by
  obtain ⟨a, _, least⟩ := Finset.exists_min_image Finset.univ J
    ⟨⟨0, pos⟩, Finset.mem_univ _⟩
  let x (i : Fin count) : ℕ :=
    if hi : i.val < t then last + J ⟨i.val, hi⟩ else last + t - (i.val + 1) + J a
  refine ⟨x, ?_, ?_⟩
  · intro i k e
    have hi := i.isLt
    have hk := k.isLt
    apply Fin.ext
    dsimp only [x] at e
    by_cases it : i.val < t <;> by_cases kt : k.val < t
    · rw [dite_eq_left it, dite_eq_left kt] at e
      exact congrArg (fun j : Fin t => j.val) (inj (Nat.add_left_cancel e))
    · rw [dite_eq_left it, dite_eq_right kt] at e
      have := least ⟨i.val, it⟩ (Finset.mem_univ _)
      omega
    · rw [dite_eq_right it, dite_eq_left kt] at e
      have := least ⟨k.val, kt⟩ (Finset.mem_univ _)
      omega
    · rw [dite_eq_right it, dite_eq_right kt] at e
      omega
  · intro i
    have hi := i.isLt
    by_cases it : i.val < t
    · exact ⟨last, ⟨i.val, it⟩, start, le_rfl, by simp only [x, dite_eq_left it]⟩
    · exact ⟨last+t-(i.val+1), a, by omega, by omega, by simp only [x, dite_eq_right it]⟩

private theorem reflected_moment_intervals_separate {first last : ℕ}
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (J : Fin t → ℕ) (inj : Function.Injective J) (pos : 0 < t)
    (start : first ≤ last) (room : h+1+first ≤ last+t)
    (pay : ∀ j, last + J j + h + 1 ≤ p)
    (u : Fin (h+1) → K)
    (vanish : ∀ d, first ≤ d → d ≤ last → ∀ j, reflectedMoment u (d + J j) = 0) :
    u = 0 := by
  obtain ⟨x, xi, repr⟩ := distinct_shifted_exponents J inj pos start room
  refine funext (paid_cauchy nz x (fun j : Fin (h+1) => j.val) xi
    Fin.val_injective ?_ u ?_)
  · intro i k
    obtain ⟨d, j, _, dl, eq⟩ := repr i
    have := pay j
    have := k.isLt
    omega
  · intro i
    obtain ⟨d, j, hd, dl, eq⟩ := repr i
    change reflectedMoment u (x i) = 0
    rw [eq]
    exact vanish d hd dl j

/-- If all split one-primitive pairings vanish, the two scalar models
cannot both be nonzero. Here w is the reverse model and u is the forward
model already expressed in powers of 1−x. The moment of index d has
denominators d+k+1; the largest is L+ℓ+h+2. -/
theorem reflected_primitive_separates
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (hh : h ≤ L) (hℓ : ℓ ≤ L) (pay : L + ℓ + h + 2 ≤ p)
    (w : Fin (ℓ + 1) → K) (u : Fin (h + 1) → K) (hw : w ≠ 0)
    (test : ∀ n b : ℕ, b ≤ n → n ≤ L →
      (∑ j, w j / ((b + j.val + 1 : ℕ) : K) *
        (∑ k, u k / ((n + 1 + j.val + k.val + 1 : ℕ) : K))) = 0) :
    u = 0 := by
  classical
  let M := reflectedMoment u
  let S := {j : Fin (ℓ + 1) // w j ≠ 0}
  let t := Fintype.card S
  let e : Fin t ≃ S := (Fintype.equivFin S).symm
  let J (j : Fin t) := (e j).val.val
  have inj : Function.Injective J :=
    Fin.val_injective.comp (Subtype.val_injective.comp e.injective)
  have bound (j : Fin t) : J j ≤ ℓ := Nat.le_of_lt_succ (e j).val.isLt
  have pos : 0 < t := by
    change 0 < Fintype.card S
    apply Fintype.card_pos_iff.mpr
    by_contra empty
    apply hw
    funext j
    change w j = 0
    by_contra live
    exact empty ⟨⟨j, live⟩⟩
  have room : t ≤ L + 1 := by
    have small : t ≤ ℓ + 1 := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val : S → Fin (ℓ + 1)) Subtype.val_injective
    omega
  have vanish (n : ℕ) (hn : t ≤ n + 1) (nl : n ≤ L) :
      ∀ j, M (n + 1 + J j) = 0 := by
    apply isolate_reflected_moments nz J inj hn (fun j => by have := bound j; omega)
      (fun j => w (e j).val) (fun j => (e j).property) M
    intro b hb
    let f (j : Fin (ℓ + 1)) := w j / ((b + j.val + 1 : ℕ) : K) * M (n + 1 + j.val)
    refine (Equiv.sum_comp e (fun j : S => f j.val)).trans ?_
    rw [← Finset.sum_subtype (p := fun j => w j ≠ 0)
      (Finset.univ.filter (fun j => w j ≠ 0)) (fun j => by simp) f]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans (test n b hb nl)
    intro j hj outside
    have z : w j = 0 := by
      by_contra live
      exact outside (Finset.mem_filter.mpr ⟨hj, live⟩)
    simp only [f, z, zero_div, zero_mul]
  apply reflected_moment_intervals_separate (first := t) (last := L+1) nz J inj pos room
    (by omega) (fun j => by have := bound j; omega) u
  intro d hd dl j
  have e := vanish (d-1) (by omega) (by omega) j
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at e

/-- Critical split budget on at least two distinct live labels. At the top
primitive grade the ordinary Cauchy tests kill the geometric mass. Each
positive-degree mass row can then replace one reciprocal test. No
physical origin observation is needed for this multi-term case. -/
theorem reflected_critical_multi_separates
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (J : Fin (t+2) → ℕ) (inj : Function.Injective J) (room : t+2 ≤ h)
    (pay : ∀ j, 2*h + J j + 1 ≤ p)
    (u : Fin (h+1) → K) (w : Fin (t+2) → K) (live : ∀ j, w j ≠ 0)
    (scale z : K)
    (mass : ∀ d, 0 < d → d ≤ h →
      (∑ j, w j * reflectedMoment u (d + J j)) = scale * z^d)
    (split : ∀ n b : ℕ, b ≤ n → n < h →
      (∑ j, w j / ((b + J j + 1 : ℕ) : K) *
        reflectedMoment u (n + 1 + J j)) = 0) :
    u = 0 := by
  have hp : 0 < h := by omega
  have last (j : Fin (t+2)) : reflectedMoment u (h + J j) = 0 := by
    have e := isolate_reflected_moments (n := h-1) nz J inj (by omega)
      (fun j => by have := pay j; omega) w live (reflectedMoment u)
      (fun b hb => split (h-1) b hb (by omega)) j
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at e
  have leading : scale * z^h = 0 := by
    rw [← mass h hp le_rfl]
    simp only [last, mul_zero, Finset.sum_const_zero]
  have positive_mass (d : ℕ) (hd : 0 < d) : scale * z^d = 0 := by
    rcases mul_eq_zero.mp leading with e | e
    · rw [e, zero_mul]
    · have zero : z = 0 := by
        by_contra live
        exact pow_ne_zero h live e
      rw [zero, zero_pow (ne_of_gt hd), mul_zero]
  apply reflected_moment_intervals_separate (first := t+1) (last := h) nz J inj
    (by omega) (by omega) (by omega) (fun j => by have := pay j; omega) u
  intro d hd dh j
  have pos : 0 < d := by omega
  have shift : d-1+1 = d := Nat.sub_add_cancel (by omega)
  have m : (∑ j, w j * reflectedMoment u (d-1+1+J j)) = 0 := by
    rw [shift, mass d pos dh, positive_mass d pos]
  have e := isolate_reflected_moments_with_ones (n := d-1) nz J inj (by omega)
    (fun j => by have := pay j; omega) w live (reflectedMoment u) m
    (fun b hb => split (d-1) b hb (by omega)) j
  rwa [shift] at e

end RKResearch.Certified.Graded.Chronological
