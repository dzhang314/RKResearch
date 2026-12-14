module

public import RKCert.ReviewedNative.Chronological.ClockFlag
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Physical width of the anchored row flag -/

namespace RKResearch.Certified.Graded.Chronological

open Module

/-- Charge one step for entering each positive level, and charge the
width of its plateau. Skipped levels have nonnegative budget. -/
theorem anchored_length {n g r e : ℕ} (cut : r + e = g + 1)
    (f : ℕ → ℕ) (mono : Monotone f) (start : f 0 = 0) (cap : f n ≤ g + r)
    (zero : ∀ i ≤ n, f i = 0 → i ≤ r)
    (flat : ∀ i j, i ≤ j → j ≤ n → 0 < f i → f i = f j →
      j + 2 * max 1 (f i - g) + (r-1-f i) ≤ i + 2 * r + e) :
    n + (r-1).choose 2 ≤ 2 * (g + 1) * r + g * g := by
  let rest (i : ℕ) := (g - i) * (r + g) +
    (g + r - max i g) * (g + r - max i g + e)
  let saved (i : ℕ) := (r-1-i).choose 2
  have drop (i : ℕ) : saved i = (r-1-(i+1)) + saved (i+1) := by
    unfold saved
    by_cases h : i < r-1
    · rw [show r-1-i = (r-1-(i+1))+1 by omega, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    · rw [show r-1-i = 0 by omega, show r-1-(i+1) = 0 by omega, zero_add]
  have step (i : ℕ) (hi : i + 1 ≤ g + r) :
      rest (i+1) + 1 + 2*r + e = rest i + 2 * max 1 (i+1-g) := by
    unfold rest
    by_cases h : i < g
    · rw [max_eq_right h, max_eq_right h.le,
        show g - i = g - (i+1) + 1 by omega, Nat.succ_mul (g-(i+1)) (r+g)]
      omega
    · rw [max_eq_left (show g ≤ i+1 by omega), max_eq_left (show g ≤ i by omega)]
      let t := g + r - (i+1)
      rw [show g + r - i = t + 1 by omega,
        show (t+1)*(t+1+e) = t*(t+e) + 2*t + 1 + e by ring]
      dsimp only [t]
      simp only [Nat.sub_eq_zero_of_le (show g ≤ i+1 by omega),
        Nat.sub_eq_zero_of_le (show g ≤ i by omega)]
      omega
  have anti {i j : ℕ} (ij : i ≤ j) (hj : j ≤ g+r) : rest j + saved i ≤ rest i + saved j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have a := ih (by omega)
      have p := step j (by omega)
      have d := drop j
      omega
  have total (j : ℕ) (hj : j ≤ n) :
      j + rest (f j) + saved 0 ≤ r + rest 0 + saved (f j) := by
    induction j using Nat.strong_induction_on
    · rename_i j ih
      by_cases z : f j = 0
      · rw [z]
        have := zero j hj z
        omega
      let ex : ∃ a, f a = f j := ⟨j, rfl⟩
      let a := Nat.find ex
      have first : f a = f j := Nat.find_spec ex
      have last : a ≤ j := Nat.find_min' ex rfl
      have pos : 0 < a := by
        by_contra! no
        rw [Nat.eq_zero_of_le_zero no, start] at first
        exact z first.symm
      have prev : f (a-1) ≠ f j := Nat.find_min ex (show a-1 < a by omega)
      have below := mono (show a-1 ≤ j by omega)
      have limit := mono hj
      have budget := anti (show f (a-1) ≤ f j - 1 by omega) (by omega)
      have pay := flat a j last hj (by omega) first
      have old := ih (a-1) (by omega) (by omega)
      have next := step (f j - 1) (by omega)
      have gain := drop (f j - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ f j)] at next gain
      omega
  have startCost : r + rest 0 = 2 * (g+1) * r + g*g := by
    simp only [rest, Nat.sub_zero, max_eq_right (Nat.zero_le g), Nat.add_sub_cancel_left, cut]
    ring
  have done := anti cap le_rfl
  rw [show saved (g+r) = 0 by unfold saved; rw [show r-1-(g+r) = 0 by omega]; decide] at done
  have t := total n le_rfl
  rw [startCost, show saved 0 = (r-1).choose 2 by simp [saved]] at t
  omega

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

/-- Ambient rows supported in the first a positions. -/
def rowPrefix (K : Type*) [Field K] (n a : ℕ) : Submodule K (Fin n → K) :=
  (LinearMap.funLeft K K (Subtype.val : {i : Fin n // ¬ i.val < a} → Fin n)).ker

theorem mem_rowPrefix {a : ℕ} {u : Fin n → K} :
    u ∈ rowPrefix K n a ↔ ∀ i : Fin n, ¬ i.val < a → u i = 0 :=
  ⟨fun h i hi => congrFun (LinearMap.mem_ker.mp h) ⟨i, hi⟩,
    fun h => LinearMap.mem_ker.mpr (funext fun i => h i.val i.property)⟩

theorem rowPrefix_mono : Monotone (rowPrefix K n) :=
  fun _ _ h _ hx => mem_rowPrefix.mpr fun i hi =>
    mem_rowPrefix.mp hx i (fun e => hi (e.trans_le h))

theorem rowPrefix_finrank {a : ℕ} (ha : a ≤ n) : finrank K (rowPrefix K n a) = a := by
  let f := LinearMap.funLeft K K (Subtype.val : {i : Fin n // ¬ i.val < a} → Fin n)
  have onto : Function.Surjective f :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_subtype,
    Fin.card_filter_val_lt, Fintype.card_fin] at h
  change finrank K f.ker = a
  omega

/-- The anchored estimate uses only the rank paid in each row prefix,
one missing coordinate in C, and the clock identity on Y. -/
theorem anchored_row_width {g r e : ℕ} (cut : r + e = g + 1)
    (x : Fin n → K) (T : (Fin n → K) →ₗ[K] (Fin n → K))
    (C Y : Submodule K (Fin n → K)) (yc : Y ≤ C) (loss : finrank K C ≤ finrank K Y + g)
    (anchor : ¬ rowPrefix K n 1 ≤ C)
    (clock : ∀ u ∈ Y, T (x * u) = x * T u - u)
    (first : ∀ i, 0 < i → finrank K (rowPrefix K n i ⊓ Y : Submodule K (Fin n → K)) ≤
      finrank K (rowPrefix K n i ⊓ (rowPrefix K n (i+e)).comap T ⊓ C : Submodule K (Fin n → K)))
    (paid : ∀ i, i + e ≤ n → i ≤
      finrank K (rowPrefix K n i ⊓ (rowPrefix K n (i+e)).comap T ⊓ C : Submodule K (Fin n → K)) + r) :
    n + (r-1).choose 2 ≤ 2 * (g + 1) * r + g * g + e := by
  let P := rowPrefix K n
  let L (i : ℕ) := P i ⊓ (P (i+e)).comap T
  let f (i : ℕ) := finrank K (L i ⊔ Y : Submodule K (Fin n → K)) - finrank K Y
  have pm : Monotone P := rowPrefix_mono
  have lm : Monotone L := fun _ _ h =>
    inf_le_inf (pm h) (Submodule.comap_mono (pm (Nat.add_le_add_right h e)))
  have fm : Monotone f := fun _ _ h =>
    Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup_right (lm h) Y)) _
  have stable (i : ℕ) (u) (hu : u ∈ P i) : x * u ∈ P i :=
    mem_rowPrefix.mpr fun j hj => by rw [Pi.mul_apply, mem_rowPrefix.mp hu _ hj, mul_zero]
  have step (i : ℕ) (u) (hu : u ∈ L i) (hy : u ∈ Y) :
      x * u ∈ L i ∧ T (x * u) = x * T u - u := by
    refine ⟨⟨stable _ _ hu.1, ?_⟩, clock u hy⟩
    change T (x * u) ∈ P (i+e)
    rw [clock u hy]
    exact (P (i+e)).sub_mem (stable _ _ hu.2) (pm (Nat.le_add_right i e) hu.1)
  have bound (i : ℕ) (hi : i ≤ n) :
      f i + finrank K (P i ⊓ C : Submodule K (Fin n → K)) ≤ i + g := by
    have h := Submodule.finrank_mono
      (sup_le_sup (show L i ≤ P i from inf_le_left) yc)
    have t := (P i).finrank_sup_add_finrank_inf_eq C
    have d : finrank K (P i) = i := rowPrefix_finrank hi
    have m := Submodule.finrank_mono (le_sup_right : Y ≤ L i ⊔ Y)
    unfold f
    omega
  have pay (i) (hi : i ≤ n-e) (he : e ≤ n) :
      i ≤ finrank K (L i ⊓ C : Submodule K (Fin n → K)) + r := paid i (by omega)
  by_cases he : e ≤ n
  · suffices n-e + (r-1).choose 2 ≤ 2*(g+1)*r + g*g by omega
    have f0 : f 0 = 0 := by
      have z : P 0 = ⊥ := eq_bot_iff.mpr (fun u hu => show u = 0 from
        funext fun i => mem_rowPrefix.mp hu i (Nat.not_lt_zero _))
      unfold f L
      rw [z, bot_inf_eq, bot_sup_eq, Nat.sub_self]
    refine anchored_length cut f fm f0 ?_ ?_ ?_
    · have b := bound (n-e) (by omega)
      have lower := pay (n-e) le_rfl he
      have h := Submodule.finrank_mono
        (inf_le_inf_right C (show L (n-e) ≤ P (n-e) from inf_le_left))
      omega
    · intro i hi hz
      have z : L i ≤ Y := by
        have h := Submodule.eq_of_le_of_finrank_le (le_sup_right : Y ≤ L i ⊔ Y)
          (Nat.sub_eq_zero_iff_le.mp hz)
        exact le_sup_left.trans h.ge
      have emp := rowFlag_plateau_le x T ⊥ ⊥ (L i) Y le_rfl
        (by simp) (by simp) (by simp) (by simpa using z) (step i)
      have l : L i = ⊥ := eq_bot_iff.mpr (by simpa using emp)
      have lower := pay i hi he
      rwa [l, bot_inf_eq, finrank_bot, zero_add] at lower
    · intro i j ij hj pos eq
      have top := Nat.add_le_of_le_sub he hj
      have start : 0 < i := by
        by_contra! bad
        rw [Nat.eq_zero_of_le_zero bad, f0] at pos
        exact (lt_irrefl 0) pos
      have strict : P i ⊓ C < P i := lt_of_le_not_ge inf_le_left fun h =>
        anchor ((pm start).trans (h.trans inf_le_right))
      have full : finrank K (P i) = i := rowPrefix_finrank (by omega)
      have gap : finrank K (P (i+e)) = i+e := rowPrefix_finrank (by omega)
      have miss := Submodule.finrank_lt_finrank_of_lt strict
      have flat : L j ≤ L i ⊔ Y := by
        have low := Submodule.finrank_mono (le_sup_right : Y ≤ L i ⊔ Y)
        have inc := sup_le_sup_right (lm ij) Y
        unfold f at eq
        exact le_sup_left.trans (Submodule.eq_of_le_of_finrank_le inc (by omega)).ge
      have small := pm (Nat.le_add_right i e)
      have coupled := rowFlag_plateau_le x T (P i) (P (i+e)) (L j) Y
        small (stable i) (stable _) (lm ij) flat (step j)
      have cost := rowFlag_plateau_cost T (P i) (P (i+e)) (L j) C C
        small (lm ij) (flat.trans (sup_le_sup_left yc (L i))) coupled
      have hi := ij.trans hj
      have a := pay i hi he
      have b := pay j hj he
      have height := bound i (by omega)
      have mixed := rowFlag_plateau_cost T (P i) (P (i+e)) (L j) C Y small (lm ij) flat coupled
      have save : finrank K (P i ⊓ Y : Submodule K (Fin n → K)) ≤
          finrank K (L i ⊓ C : Submodule K (Fin n → K)) := first i start
      have basic := Submodule.finrank_mono (inf_le_left : L i ⊓ C ≤ L i)
      have fy : finrank K (L i) ≤ f i + finrank K (L i ⊓ Y : Submodule K (Fin n → K)) := by
        have h := (L i).finrank_sup_add_finrank_inf_eq Y
        unfold f
        omega
      dsimp only [L] at cost mixed save basic fy a b
      omega
  · rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul (show r-1 ≤ g by omega) (show r-1-1 ≤ g by omega)
    omega

end

end RKResearch.Certified.Graded.Chronological
