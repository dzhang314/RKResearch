module

public import RKCert.ReviewedNative.FiniteCauchy
import RKCert.ReviewedNative.FiniteClockMomentLadder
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

section NodalTail

open Polynomial RKCert.Endpoint RKCert.ReviewedNative.FiniteClockMoments

/-- A positive shift removes the zero clock. If all remaining clocks
are roots of the hull, a single nonzero monomial read can only multiply
a vanishing coefficient of that hull. -/
private theorem nodalHull_read_single {ι : Type*} [Fintype ι]
    (r μ : ι → K) (S : Finset K) {e q : ℕ} (positive : 0 < e)
    (cover : ∀ i, r i ≠ 0 → r i ∉ S → μ i = 0) (a : K)
    (test : ∀ k ≤ S.card, (∑ i, μ i * (r i)^(e+k)) = if k = q then a else 0) :
    a * (nodalHull S).coeff q = 0 := by
  classical
  let L : K[X] →ₗ[K] K := ∑ i, (μ i * (r i)^e) • leval (r i)
  have eval (P : K[X]) : L P = ∑ i, (μ i * (r i)^e) * P.eval (r i) := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, leval_apply, smul_eq_mul]
  have mono (k : ℕ) (hk : k < S.card+1) : (L - a • lcoeff K q) (X ^ k) = 0 := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, eval, eval_pow, eval_X,
      mul_assoc, ← pow_add, lcoeff_apply, coeff_X_pow, smul_eq_mul]
    rw [test k (Nat.le_of_lt_succ hk)]
    by_cases eq : k = q
    · rw [ite_eq_left eq, ite_eq_left eq.symm, mul_one, sub_self]
    · rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), mul_zero, sub_self]
  have roots : L (nodalHull S) = 0 := by
    rw [eval]
    apply Finset.sum_eq_zero
    intro i _
    by_cases zero : r i = 0
    · simp only [zero, zero_pow (ne_of_gt positive), mul_zero, zero_mul]
    by_cases mem : r i ∈ S
    · rw [nodalHull_eval_of_mem mem, mul_zero]
    · simp only [cover i zero mem, zero_mul]
  have read := linearMap_zero_of_monomials (L - a • lcoeff K q) mono (nodalHull S)
    (by rw [natDegree_nodalHull]; omega)
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, roots, lcoeff_apply, smul_eq_mul,
    zero_sub, neg_eq_zero] using read

/-- At most `h` nonzero clocks cannot realize a moment window beginning
with a nonzero read and followed by `h` zeros. The zero-shift case uses
one more paid moment, then the square shifted Cauchy test. -/
theorem reflected_moment_window_zero_of_clock_cap {ι : Type*} [Fintype ι]
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0) (pay : 2*h+2 ≤ p)
    (u : Fin (h+1) → K) (r μ : ι → K) (S : Finset K)
    (cap : S.card ≤ h) (off : 0 ∉ S)
    (cover : ∀ i, r i ≠ 0 → r i ∉ S → μ i = 0) {j : ℕ}
    (read : ∀ n ≤ max (j+h) (h+1), (∑ i, μ i * (r i)^n) = reflectedMoment u n)
    (window : ∀ k, 0 < k → k ≤ h → reflectedMoment u (k+j) = 0) :
    reflectedMoment u j = 0 := by
  by_cases j0 : j = 0
  · subst j
    let e := h+1-S.card
    have top : reflectedMoment u (h+1) = 0 := by
      have single := nodalHull_read_single r μ S (e:=e) (q:=S.card)
        (by dsimp only [e]; omega) cover (reflectedMoment u (h+1)) (by
          intro k hk
          rw [read (e+k) (by dsimp only [e]; omega)]
          by_cases eq : k = S.card
          · rw [ite_eq_left eq, show e+k = h+1 by dsimp only [e]; omega]
          · rw [ite_eq_right eq]
            simpa only [Nat.add_zero] using
              window (e+k) (by dsimp only [e]; omega) (by dsimp only [e]; omega))
      have one : (nodalHull S).coeff S.card = 1 := by
        simpa only [natDegree_nodalHull] using (monic_nodalHull S).coeff_natDegree
      simpa only [one, mul_one] using single
    have pure : u = 0 := by
      refine funext (paid_cauchy nz (fun i : Fin (h+1) => 1+i.val)
        (fun i => i.val) (fun i k eq => Fin.ext (Nat.add_left_cancel eq))
        Fin.val_injective (fun i k => by have := i.isLt; have := k.isLt; omega) u ?_)
      intro i
      change reflectedMoment u (1+i.val) = 0
      by_cases eq : 1+i.val = h+1
      · exact (congrArg (reflectedMoment u) eq).trans top
      · simpa only [Nat.add_zero] using
          window (1+i.val) (by omega) (by have := i.isLt; omega)
    simp only [pure, reflectedMoment, Pi.zero_apply, zero_div, Finset.sum_const_zero]
  · have single := nodalHull_read_single r μ S (e:=j) (q:=0) (by omega) cover
      (reflectedMoment u j) (by
        intro k hk
        rw [read (j+k) (by omega)]
        by_cases eq : k = 0
        · rw [ite_eq_left eq, eq, Nat.add_zero]
        · rw [ite_eq_right eq, Nat.add_comm j k]
          exact window k (by omega) (hk.trans cap))
    rw [coeff_zero_eq_eval_zero] at single
    exact (mul_eq_zero.mp single).resolve_right (hull_eval_ne_zero S off)

end NodalTail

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

/-- A nonpure critical crossing can only have one live opposite
coefficient, nonzero overlap, and vanishing reflected clock. Its leading
evaluation cannot vanish either: that would pay the last missing row. -/
theorem reflected_critical_exception_of_support_card
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (pay : 2*h+ℓ+1 ≤ p)
    (u : Fin (h+1) → K) (w : Fin (ℓ+1) → K) (ulive : u ≠ 0) (wlive : w ≠ 0)
    (support : Nat.card {j : Fin (ℓ+1) // w j ≠ 0} ≤ h) (scale z : K)
    (mass : ∀ d ≤ h, (∑ j, w j * reflectedMoment u (d + j.val)) = scale * z^d)
    (split : ∀ n b : ℕ, b ≤ n → n < h →
      (∑ j, w j / ((b + j.val + 1 : ℕ) : K) *
        reflectedMoment u (n + 1 + j.val)) = 0) :
    scale ≠ 0 ∧ z = 0 ∧ (∑ k, u k) ≠ 0 ∧
      ∃ j, w j ≠ 0 ∧ ∀ k ≠ j, w k = 0 := by
  classical
  let S := {j : Fin (ℓ+1) // w j ≠ 0}
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra no
    apply wlive
    funext j
    exact Classical.not_not.mp (fun live => no ⟨j, live⟩)
  have card : Fintype.card S ≤ h := by
    change Nat.card S ≤ h at support
    simpa only [Nat.card_eq_fintype_card] using support
  have hp : 0 < h := (Fintype.card_pos_iff.mpr (show Nonempty S from ⟨⟨j, hj⟩⟩)).trans_le card
  by_cases multi : 2 ≤ Fintype.card S
  · exfalso
    apply ulive
    let r := Fintype.card S - 2
    let E : Fin (r+2) ≃ S :=
      (finCongr (by dsimp only [r]; omega)).trans (Fintype.equivFin S).symm
    let J (k : Fin (r+2)) := (E k).val.val
    have room : r+2 ≤ h := by dsimp only [r]; omega
    have injE : Function.Injective (fun k : Fin (r+2) => (E k).val) :=
      Subtype.val_injective.comp E.injective
    have sumE (f : Fin (ℓ+1) → K) (off : ∀ i, w i = 0 → f i = 0) :
        (∑ k, f (E k).val) = ∑ i, f i := by
      refine Fintype.sum_of_injective _ injE _ _ ?_ (fun _ => rfl)
      intro i hi
      apply off
      by_contra live
      exact hi ⟨E.symm ⟨i, live⟩, congrArg Subtype.val (E.apply_symm_apply ⟨i, live⟩)⟩
    refine reflected_critical_multi_separates nz J (Fin.val_injective.comp injE) room
      (fun k => by have := (E k).val.isLt; dsimp only [J]; omega)
      u (fun k => w (E k).val) (fun k => (E k).property) scale z ?_ ?_
    · intro d _ dh
      exact (sumE _ (fun k off => by rw [off, zero_mul])).trans (mass d dh)
    · intro n b hb hn
      exact (sumE _ (fun k off => by rw [off, zero_div, zero_mul])).trans (split n b hb hn)
  have uniq : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have others (k : Fin (ℓ+1)) (ne : k ≠ j) : w k = 0 := by
    by_contra live
    exact ne (congrArg Subtype.val (uniq.elim ⟨k, live⟩ ⟨j, hj⟩))
  have single (f : Fin (ℓ+1) → K) (off : ∀ k, w k = 0 → f k = 0) :
      (∑ k, f k) = f j := by
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    intro k _ ne
    exact off k (others k ne)
  let M := reflectedMoment u
  have mono_mass (d : ℕ) (dh : d ≤ h) : w j * M (d+j.val) = scale * z^d :=
    (single _ (fun k off => by rw [off, zero_mul])).symm.trans (mass d dh)
  have moments (n : ℕ) (nh : n < h) : M (n+1+j.val) = 0 := by
    have e := (single _ (fun k off => by rw [off, zero_div, zero_mul])).symm.trans
      (split n 0 (Nat.zero_le n) nh)
    exact (mul_eq_zero.mp e).resolve_left
      (div_ne_zero hj (nz _ (by omega) (by have := j.isLt; omega)))
  have s_live : scale ≠ 0 := by
    intro zero
    apply ulive
    apply reflected_moment_intervals_separate (first := 0) (last := h)
      nz (fun _ : Fin 1 => j.val) (fun k l _ => (Fin.eq_zero k).trans (Fin.eq_zero l).symm)
      (by decide) (Nat.zero_le h) (by omega) (fun _ => by have := j.isLt; omega) u
    intro d _ dh _
    have e := mono_mass d dh
    rw [zero, zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hj
  have z0 : z = 0 := by
    by_contra live
    have e := mono_mass h le_rfl
    have top := moments (h-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at top
    rw [top, mul_zero] at e
    exact mul_ne_zero s_live (pow_ne_zero h live) e.symm
  refine ⟨s_live, z0, ?_, j, hj, others⟩
  intro origin
  apply ulive
  apply reflected_moments_zero_of_anchor (d := j.val+1) nz
    (by have := j.isLt; omega) u origin
  intro i
  change M (j.val+1+i.val) = 0
  rw [show j.val+1+i.val = i.val+1+j.val by omega]
  exact moments i.val i.isLt

/-- A strict grade difference automatically pays for the support cap. -/
theorem reflected_critical_exception
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p)
    (u : Fin (h+1) → K) (w : Fin (ℓ+1) → K) (ulive : u ≠ 0) (wlive : w ≠ 0)
    (scale z : K)
    (mass : ∀ d ≤ h, (∑ j, w j * reflectedMoment u (d + j.val)) = scale * z^d)
    (split : ∀ n b : ℕ, b ≤ n → n < h →
      (∑ j, w j / ((b + j.val + 1 : ℕ) : K) *
        reflectedMoment u (n + 1 + j.val)) = 0) :
    scale ≠ 0 ∧ z = 0 ∧ (∑ k, u k) ≠ 0 ∧
      ∃ j, w j ≠ 0 ∧ ∀ k ≠ j, w k = 0 := by
  classical
  have cap : Nat.card {j : Fin (ℓ+1) // w j ≠ 0} ≤ h := by
    rw [Nat.card_eq_fintype_card]
    have bound := Fintype.card_le_of_injective
      (Subtype.val : {j : Fin (ℓ+1) // w j ≠ 0} → Fin (ℓ+1)) Subtype.val_injective
    rw [Fintype.card_fin] at bound
    exact bound.trans (Nat.succ_le_of_lt less)
  exact reflected_critical_exception_of_support_card nz pay u w ulive wlive cap scale z mass split

end RKResearch.Certified.Graded.Chronological
