module

public import RKCert.ReviewedNative.Chronological.Band
public import RKCert.ReviewedNative.Chronological.SevenJets

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # From a literal common residual to the seven-jet obstruction

Scratch proof draft. The only division introduced here is by u₁, after
its nonvanishing is proved. Variables outside the finite band are padded
by zero only to fit the coefficient lemma's Nat-indexed interface.
-/
namespace RKResearch.Certified.Graded.Chronological

open Module
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

private def pad {n : ℕ} {M : Type*} [Zero M] (f : Fin n → M) (j : ℕ) : M :=
  if h : j < n then f ⟨j, h⟩ else 0

@[simp] private theorem pad_mk {n : ℕ} {M : Type*} [Zero M] (f : Fin n → M)
    {j : ℕ} (h : j < n) : pad f j = f ⟨j, h⟩ := by simp [pad, h]

@[simp] private theorem pad_fin {n : ℕ} {M : Type*} [Zero M] (f : Fin n → M)
    (j : Fin n) : pad f j.val = f j := pad_mk f j.isLt

private theorem sum_guard (f : ℕ → K) {m n : ℕ} (bound : m ≤ n) :
    (∑ j : Fin n, if j.val < m then f j.val else 0) = ∑ j ∈ Finset.range m, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then f j else 0)]
  symm
  calc
    _ = ∑ j ∈ Finset.range m, if j < m then f j else 0 :=
      Finset.sum_congr rfl (fun j hj => by simp [Finset.mem_range.mp hj])
    _ = _ := Finset.sum_subset (Finset.range_mono bound) (fun j _ hj => by
      have hn : ¬j < m := fun lt => hj (Finset.mem_range.mpr lt)
      simp [hn])

private theorem independent_no_prefix (h : Fin 7 → Fin 7 → K)
    (ind : LinearIndependent K h) {i : ℕ} (hi : i < 7) (a : ℕ → K)
    (eq : ∀ k : Fin 7,
      h ⟨i, hi⟩ k = ∑ j ∈ Finset.range i, a j * pad (fun l => h l k) j) : False := by
  classical
  let r : Fin 7 := ⟨i, hi⟩
  let c (j : Fin 7) := Pi.single (M := fun _ : Fin 7 => K) r (1 : K) j - if j.val < i then a j.val else 0
  have z : ∑ j, c j • h j = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c,
      sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    have e : (∑ j : Fin 7, Pi.single (M := fun _ : Fin 7 => K) r (1 : K) j * h j k) = h r k := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
      · simp
    rw [e, eq k]
    simp_rw [ite_mul, zero_mul]
    simpa only [pad_fin] using
      (sum_guard (fun j => a j * pad (fun l => h l k) j) hi.le).symm
  have z' := Fintype.linearIndependent_iff.mp ind c z r
  simp [c, r] at z'

private theorem occupied_column (h : Fin 7 → Fin 7 → K) (ind : LinearIndependent K h) (k : Fin 7) :
    ∃ i : Fin 7, h i k ≠ 0 := by
  classical
  by_contra! z
  have full : Submodule.span K (Set.range h) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card ind, Fintype.card_fin, Module.finrank_fin_fun])
  have kill : Submodule.span K (Set.range h) ≤ (LinearMap.proj k).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact z i
  have e : Pi.single k (1 : K) ∈ (LinearMap.proj k).ker := kill (by rw [full]; trivial)
  exact one_ne_zero (by simpa only [LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] using e)

private def rawH (J : RawSevenJets K) (i k : ℕ) : K := pad (fun i => pad (J.h i) k) i
private def rawB (J : RawSevenJets K) (i j : ℕ) : K := pad (fun i => pad (J.B i) j) i

private theorem raw_clock (J : RawSevenJets K) {i k : ℕ} (hi : i < 7) (hk : k < 6) :
    ((k+1 : ℕ) : K) * rawH J i (k+1) =
      pad J.x i * rawH J i k + pad J.u i * pad J.r k := by
  simpa only [rawH, pad_mk, Fin.succ_mk, Fin.castSucc_mk, hi, hk, Nat.lt_trans hk (by decide : 6 < 7),
    show k+1 < 7 from Nat.succ_lt_succ hk] using J.clock ⟨i, hi⟩ ⟨k, hk⟩

private theorem raw_primitive (J : RawSevenJets K) {i k : ℕ} (hi : i < 7) (hk : k < 6) :
    rawH J i (k+1) =
      (∑ j ∈ Finset.range i, rawB J i j * rawH J j k) + pad J.u i * pad J.t k := by
  have lower (j : ℕ) (hj : j < 7) (ge : i ≤ j) : rawB J i j = 0 := by
    simpa only [rawB, pad_mk, hi, hj] using J.strict ⟨i, hi⟩ ⟨j, hj⟩ ge
  let f (j : ℕ) := rawB J i j * rawH J j k
  have e : (∑ j ∈ Finset.range i, f j) = ∑ j ∈ Finset.range 7, f j := by
    apply Finset.sum_subset (Finset.range_mono hi.le)
    intro j hj ge
    simp only [f, lower j (Finset.mem_range.mp hj) (le_of_not_gt (fun h =>
      ge (Finset.mem_range.mpr h))), zero_mul]
  change rawH J i (k+1) = (∑ j ∈ Finset.range i, f j) + _
  rw [e, ← Fin.sum_univ_eq_sum_range]
  simpa only [f, rawH, rawB, pad_mk, pad_fin, Fin.succ_mk, Fin.castSucc_mk, hi, hk,
    show k < 7 by omega, show k+1 < 7 by omega] using J.primitive ⟨i, hi⟩ ⟨k, hk⟩

private theorem raw_first (J : RawSevenJets K) {k : ℕ} (hk : k < 7) :
    rawH J 0 k = RKResearch.SevenJets.impulse k := by
  have eq : (⟨k,hk⟩ : Fin 7) = 0 ↔ k = 0 := by
    constructor
    · exact fun h => congrArg Fin.val h
    · exact fun h => Fin.ext h
  simpa only [rawH, pad_mk, Fin.mk_zero, show 0 < 7 by decide, hk, RKResearch.SevenJets.impulse, eq]
    using J.first ⟨k, hk⟩

private theorem second_residual_nonzero (J : RawSevenJets K) : pad J.u 1 ≠ 0 := by
  intro z
  have tail {k : ℕ} (pos : 0 < k) (bound : k < 6) : rawH J 1 (k+1) = 0 := by
    rw [raw_primitive J (by decide : 1 < 7) bound, z, zero_mul, add_zero]
    simp [raw_first J (show k < 7 by omega),
      RKResearch.SevenJets.impulse, Nat.ne_of_gt pos]
  have firstDeg : rawH J 1 1 = 0 := by
    have a := raw_clock J (by decide : 1 < 7) (by decide : 1 < 6)
    rw [tail (by decide : 0 < 1) (by decide : 1 < 6), mul_zero, z, zero_mul, add_zero] at a
    rcases mul_eq_zero.mp a.symm with x | h
    · have b := raw_clock J (by decide : 1 < 7) (by decide : 0 < 6)
      simpa only [Nat.zero_add, Nat.cast_one, one_mul, x, z, zero_mul, add_zero] using b
    · exact h
  apply independent_no_prefix J.h J.independent (show 1 < 7 by decide) (fun _ => rawH J 1 0)
  intro k
  have e : rawH J 1 k.val = rawH J 1 0 * rawH J 0 k.val := by
    rw [raw_first J k.isLt]
    by_cases k0 : k.val = 0
    · simp [RKResearch.SevenJets.impulse, k0]
    · have zz : rawH J 1 k.val = 0 := by
        by_cases k1 : k.val = 1
        · simpa [k1] using firstDeg
        · have e : k.val - 1 + 1 = k.val := by omega
          rw [← e]
          exact tail (by omega) (by have := k.isLt; omega)
      simp [RKResearch.SevenJets.impulse, k0, zz]
  simpa only [rawH, pad_mk, show 1 < 7 by decide, show 0 < 7 by decide, pad_fin,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using e

private theorem adjusted_independent (h : Fin 7 → Fin 7 → K)
    (ind : LinearIndependent K h) (q : Fin 7 → K) (q1 : q 1 = 0) :
    LinearIndependent K (fun i => h i - q i • h 1) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a e m
  let Q : K := ∑ j, a j * q j
  have ee : ∑ j, a j • h j = Q • h 1 := by
    apply sub_eq_zero.mp
    simpa only [smul_sub, smul_smul, Finset.sum_sub_distrib, Finset.sum_smul, Q] using e
  let b (j : Fin 7) := a j - Pi.single (M := fun _ : Fin 7 => K) 1 Q j
  have eb : ∑ j, b j • h j = 0 := by
    simp only [b, sub_smul, Finset.sum_sub_distrib]
    rw [ee, sub_eq_zero, Finset.sum_eq_single (1 : Fin 7)]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp
  have z := Fintype.linearIndependent_iff.mp ind b eb
  have az (j : Fin 7) (hj : j ≠ 1) : a j = 0 := by
    simpa only [b, Pi.single_eq_of_ne hj, sub_zero] using z j
  have qz : Q = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 1
    · simp [hj, q1]
    · simp [az j hj]
  simpa [b, qz] using z m

theorem RawSevenJets.exists_packet (J : RawSevenJets K) : Nonempty (RKResearch.SevenJets.Packet K) := by
  classical
  let q (i : ℕ) : K := if 2 ≤ i then pad J.u i / pad J.u 1 else 0
  let H (i k : ℕ) := rawH J i k - q i * rawH J 1 k
  let F (i j : ℕ) := rawB J i j - if j = 0 then q i * rawB J 1 0 else 0
  let D (i j : ℕ) := F i j + if j = 1 then ∑ l ∈ Finset.range i, F i l * q l else 0
  have q_zero : q 0 = 0 := by simp [q]
  have q_one : q 1 = 0 := by simp [q]
  have h1 (k : ℕ) : H 1 k = rawH J 1 k := by simp only [H, q_one, zero_mul, sub_zero]
  have q_cancel {i : ℕ} (hi : 2 ≤ i) : q i * pad J.u 1 = pad J.u i := by
    have e : q i = pad J.u i / pad J.u 1 := by simp [q, hi]
    rw [e]
    exact div_mul_cancel₀ _ (second_residual_nonzero J)
  have elimEq (i k : Fin 7) :
      H i.val k.val = (J.h i - q i.val • J.h 1) k := by
    simp only [H, rawH, pad_mk, pad_fin, show 1 < 7 by decide, Fin.mk_one, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  let G (i : Fin 7) : Fin 7 → K := J.h i - q i.val • J.h 1
  have eqG (i k : Fin 7) : H i.val k.val = G i k := elimEq i k
  have ind : LinearIndependent K G := adjusted_independent J.h J.independent _ q_one
  refine ⟨⟨H, pad J.x, fun i => q i * (pad J.x i - pad J.x 1), D, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk
    simpa only [H, q_zero, zero_mul, sub_zero] using raw_first J hk
  · intro i i2 hi k hk
    have d := raw_clock J hi hk
    have d1 := raw_clock J (by decide : 1 < 7) hk
    simp only [h1, H]
    linear_combination d - q i * d1 + pad J.r k * (q_cancel i2).symm
  · intro i i2 hi k hk
    have v := raw_primitive J hi hk
    have v1 := raw_primitive J (by decide : 1 < 7) hk
    have v1a : rawH J 1 (k+1) = rawB J 1 0 * rawH J 0 k + pad J.u 1 * pad J.t k := by
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using v1
    have t : (∑ j ∈ Finset.range i, (if j = 0 then q i * rawB J 1 0 else 0) * rawH J j k) =
        q i * rawB J 1 0 * rawH J 0 k := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · exact fun nh => (nh (Finset.mem_range.mpr (by omega))).elim
    have start : H i (k+1) = ∑ j ∈ Finset.range i, F i j * rawH J j k := by
      simp only [F, sub_mul, Finset.sum_sub_distrib, t, H]
      linear_combination v - q i * v1a + pad J.t k * (q_cancel i2).symm
    have plus : ∑ j ∈ Finset.range i, (if j = 1 then ∑ l ∈ Finset.range i, F i l * q l else 0) * H j k =
        (∑ l ∈ Finset.range i, F i l * q l) * H 1 k := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj; simp [hj]
      · exact fun nh => (nh (Finset.mem_range.mpr (by omega))).elim
    rw [start]
    simp only [D, add_mul, Finset.sum_add_distrib, plus, Finset.sum_mul, h1, H]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro k hk
    have kn : k < 7 := by rcases hk with rfl | rfl <;> decide
    obtain ⟨i, h⟩ := occupied_column G ind (⟨k, kn⟩ : Fin 7)
    exact ⟨i.val, i.isLt, fun z => h ((elimEq i ⟨k,kn⟩).symm.trans z)⟩
  · intro i _ hi ⟨a, eq⟩
    have hi7 : i < 7 := by omega
    apply independent_no_prefix G ind hi7 a
    intro k
    rw [← eqG ⟨i,hi7⟩ k, eq k.val k.isLt]
    apply Finset.sum_congr rfl
    intro j hj
    have h : j < 7 := lt_trans (Finset.mem_range.mp hj) hi7
    rw [pad_mk _ h, ← eqG ⟨j,h⟩ k]

theorem RawSevenJets.impossible (J : RawSevenJets K) (pay : RKResearch.SevenJets.Paid K) : False := by
  obtain ⟨P⟩ := J.exists_packet
  exact P.impossible pay

end
end RKResearch.Certified.Graded.Chronological
