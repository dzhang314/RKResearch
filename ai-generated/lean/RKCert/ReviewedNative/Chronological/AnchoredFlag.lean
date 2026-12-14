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
theorem anchored_telescope {n g r e m t : ℕ} (cut : r + e = g + 1) (rate : m ≤ 2) (early : t ≤ g)
    (short : t ≤ r)
    (f q : ℕ → ℕ) (mono : Monotone f) (start : f 0 = 0) (cap : f n ≤ g + r)
    (zero : ∀ i ≤ n, f i = 0 → q i + n ≤ q n + r)
    (flat : ∀ i j, i ≤ j → j ≤ n → 0 < i → f (i-1) < f i → f i = f j →
      q j + 2 * max 1 (f i - g) + m * (t-f i) ≤ q (i-1) + 1 + 2 * r + e) :
    n + m * (t.choose 2) ≤ 2 * (g + 1) * r + g * g := by
  let rest (i : ℕ) := (g - i) * (r + g) +
    (g + r - max i g) * (g + r - max i g + e)
  let saved (i : ℕ) := m * (t-i).choose 2
  have drop (i : ℕ) : saved i = m * (t-(i+1)) + saved (i+1) := by
    unfold saved
    by_cases h : i < t
    · rw [show t-i = (t-(i+1))+1 by omega, Nat.choose_succ_succ' _ 1, Nat.choose_one_right, Nat.mul_add]
    · rw [show t-i = 0 by omega, show t-(i+1) = 0 by omega, Nat.mul_zero, zero_add]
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
      have h := Nat.mul_le_mul_right (t-(j+1)) rate
      omega
  have total (j : ℕ) (hj : j ≤ n) :
      q j + n + rest (f j) + saved 0 ≤ q n + (r + rest 0) + saved (f j) := by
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
      have pay := flat a j last hj pos (by omega) first
      rw [first] at pay
      have old := ih (a-1) (by omega) (by omega)
      have next := step (f j - 1) (by omega)
      have gain := drop (f j - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ f j)] at next gain
      omega
  have startCost : r + rest 0 = 2 * (g+1) * r + g*g := by
    simp only [rest, Nat.sub_zero, max_eq_right (Nat.zero_le g), Nat.add_sub_cancel_left, cut]
    ring
  have done := anti cap le_rfl
  rw [show saved (g+r) = 0 by unfold saved; rw [show t-(g+r) = 0 by omega]; simp] at done
  have endCost := total n le_rfl
  rw [startCost, show saved 0 = m * (t.choose 2) by simp [saved]] at endCost
  omega

/-- Physical-width specialization, charging each step in its original prefix. -/
theorem anchored_length {n g r e : ℕ} (cut : r + e = g + 1)
    (f : ℕ → ℕ) (mono : Monotone f) (start : f 0 = 0) (cap : f n ≤ g + r)
    (zero : ∀ i ≤ n, f i = 0 → i ≤ r)
    (flat : ∀ i j, i ≤ j → j ≤ n → 0 < f i → f i = f j →
      j + 2 * max 1 (f i - g) + (r-1-f i) ≤ i + 2 * r + e) :
    n + (r-1).choose 2 ≤ 2 * (g + 1) * r + g * g := by
  simpa only [one_mul] using
    (anchored_telescope cut (show 1 ≤ 2 by decide) (show r-1 ≤ g by omega)
      (by omega) f id mono start cap
      (fun i hi hz => by simp only [id_eq]; have := zero i hi hz; omega)
      (fun i j ij hj pos prev eq => by
        have := flat i j ij hj (by omega) eq
        simp only [id_eq, one_mul]
        omega))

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
theorem anchored_row_telescope {g r e s : ℕ} (cut : r + e = g + 1)
    (shift : s ≤ 1) (fits : s ≤ e)
    (x : Fin n → K) (T : (Fin n → K) →ₗ[K] (Fin n → K))
    (C Y : Submodule K (Fin n → K)) (yc : Y ≤ C) (loss : finrank K C ≤ finrank K Y + g)
    (anchor : ¬ rowPrefix K n 1 ≤ C)
    (clock : ∀ u ∈ Y, T (x * u) = x * T u - u)
    (first : ∀ i, 0 < i+s → finrank K (rowPrefix K n (i+s) ⊓ Y : Submodule K (Fin n → K)) ≤
      finrank K (rowPrefix K n i ⊓ (rowPrefix K n (i+e)).comap T ⊓ C : Submodule K (Fin n → K)))
    (paid : ∀ i, i + e ≤ n → i ≤
      finrank K (rowPrefix K n i ⊓ (rowPrefix K n (i+e)).comap T ⊓ C : Submodule K (Fin n → K)) + r) :
    n + 2 * (r+s-1).choose 2 ≤ 2 * (g + 1) * r + g * g + e := by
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
  · suffices n-e + 2 * (r+s-1).choose 2 ≤ 2*(g+1)*r + g*g by omega
    have z : P 0 = ⊥ := eq_bot_iff.mpr (fun u hu => show u = 0 from
      funext fun i => mem_rowPrefix.mp hu i (Nat.not_lt_zero _))
    have f0 : f 0 = 0 := by
      unfold f L
      rw [z, bot_inf_eq, bot_sup_eq, Nat.sub_self]
    -- Charge only the larger of the two prefix lower bounds.  Both are
    -- functions grow at most by one under a one-coordinate extension.
    let q (i : ℕ) := max (finrank K (P (i+s) ⊓ Y : Submodule K (Fin n → K))) (i-r)
    have below (i) (hi : i ≤ n-e) :
        q i ≤ finrank K (L i ⊓ C : Submodule K (Fin n → K)) := by
      refine max_le ?_ (by have := pay i hi he; omega)
      by_cases h : 0 < i+s
      · exact first i h
      · rw [show i+s=0 by omega, z, bot_inf_eq, finrank_bot]
        exact Nat.zero_le _
    have dim (i) :
        finrank K (L i) ≤ f i + finrank K (L i ⊓ Y : Submodule K (Fin n → K)) := by
      have h := (L i).finrank_sup_add_finrank_inf_eq Y
      unfold f
      omega
    have basic (i) (hi : i ≤ n-e) : q i ≤ finrank K (L i) :=
      (below i hi).trans (Submodule.finrank_mono inf_le_left)
    refine anchored_telescope cut le_rfl (show r+s-1 ≤ g by omega) (by omega) f q fm f0 ?_ ?_ ?_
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
      have low := basic i hi
      rw [l, finrank_bot] at low
      have last : n-e-r ≤ q (n-e) := le_max_right _ _
      omega
    · intro i j ij hj start prev eq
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
      by_cases early : f i < r+s-1
      · have paidY := rowFlag_plateau_cost T (P i) (P (i+e)) (L j) Y Y small (lm ij) flat coupled
        have older : f (i-s) + s ≤ f i := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp shift with h | h
          · simp [h]
          · rw [h]; exact prev
        have y := Submodule.finrank_mono (inf_le_inf_right Y (lm (Nat.sub_le i s)))
        have a := (basic (i-s) (by omega)).trans (dim _)
        have b := (basic j hj).trans (dim _)
        have u : finrank K (P i ⊓ Y : Submodule K (Fin n → K)) ≤ q (i-s) := by
          unfold q
          rw [Nat.sub_add_cancel (by omega : s ≤ i)]
          exact le_max_left _ _
        have v : finrank K (P i ⊓ Y : Submodule K (Fin n → K)) + s ≤ q (i-1) + 1 := by
          have a' := (P (i-1+s)).finrank_sup_add_finrank_inf_eq Y
          have b' := (P i).finrank_sup_add_finrank_inf_eq Y
          have le := Submodule.finrank_mono (sup_le_sup_right (pm (show i-1+s ≤ i by omega)) Y)
          have d : finrank K (P (i-1+s)) = i-1+s := rowPrefix_finrank (by omega)
          unfold q
          omega
        dsimp only [L] at paidY a b y
        omega
      · have a := pay i hi he
        have b := below j hj
        have height := bound i (by omega)
        have v : i-1-r ≤ q (i-1) := le_max_right _ _
        dsimp only [L] at cost a b
        omega
  · rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul (show r+s-1 ≤ g by omega) (show r+s-1-1 ≤ g by omega)
    omega

/-- The unshifted version uses the same prefix bound without a look back. -/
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
  have h := anchored_row_telescope cut (show 0 ≤ 1 by decide) (Nat.zero_le e) x T C Y yc
    loss anchor clock first paid
  rw [Nat.add_zero] at h
  omega

end

end RKResearch.Certified.Graded.Chronological
