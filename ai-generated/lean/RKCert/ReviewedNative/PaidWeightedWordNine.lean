module

public import RKCert.ReviewedNative.PaidWeightedWordMidpoint
public import RKCert.ReviewedNative.EndpointAdjoint

import RKCert.ReviewedNative.ACWordDIRKUniform
import RKCert.ReviewedNative.GradedPrefix
import Lean.Elab.Tactic.Omega

public section

/-! # Weighted word order and the last live physical position -/

namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree Module Reverse RingNodeInterpolation
open scoped FiniteRootedTree Matrix

variable {K : Type*} [Field K] {s m r : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem weightedBaseZero (ho : HasWeightedACWordOrder m r A b)
    {j : ℕ} (pay : j+1 ≤ r) : acWordZeroSpace A j ≤ (row b).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,ht,hu,he,hd,rfl⟩
  change row b (normTree A t - normTree A u) = 0
  rw [map_sub, sub_eq_zero]
  have et := ho t ht (hd.trans pay)
  have eu := ho u hu (by rw [← he]; exact hd.trans pay)
  rw [← he] at eu
  exact (IsUnit.of_mul_eq_one _ et).mul_left_cancel (et.trans eu.symm)

-- The same normalized-primitive advance as mat_acWordZeroSpace, with
-- the unit of the source order supplied directly, not by ordinary order.
private theorem weightedAdvance (j : ℕ)
    (units : ∀ n : ℕ, 0 < n → n ≤ j+1 → IsUnit (n : K)) :
    acWordZeroSpace A j ≤ (acWordZeroSpace A (j+1)).comap (mat A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,ht,hu,he,hd,rfl⟩
  have advance : normTree A (.leaf ◂ t) - normTree A (.leaf ◂ u) ∈
      acWordZeroSpace A (j+1) := Submodule.subset_span
    ⟨_,_,.primitive ht,.primitive hu,(by simp only [order, he]),
      (by simp only [order, PNat.add_coe, PNat.one_coe]; omega),rfl⟩
  rw [normTree_unary, normTree_unary, ← he, ← smul_sub, ← map_sub] at advance
  exact ((acWordZeroSpace A (j+1)).smul_mem_iff_of_isUnit
    (units _ t.order.pos hd)).mp advance

private theorem weightedForward (ho : HasWeightedACWordOrder m r A b)
    (paid : IsUnit ((m+r).factorial : K)) {n : ℕ} (payNode : 2 ≤ r) (budget : n+1 ≤ r)
    (strict : ∀ i j, i ≤ j → A i j = 0) : n ≤ finrank K (acWordZeroSpace A (n+1)) := by
  have c : diag (nodes A) (1 : Fin s → K) = nodes A := by ext i; simp
  have payNode : wordBetaDen K m 2 * row b (nodes A) = 1 := by
    simpa only [order, PNat.one_coe, normTree_leaf, probe, row_apply, dotProduct,
      pow_one, Pi.one_apply, mul_one] using
      ho.clock_probe ACWordTree.leaf 1 (by simp only [order, PNat.one_coe]; omega)
  have nz : row b (nodes A) ≠ 0 := by
    intro z
    rw [z, mul_zero] at payNode
    exact zero_ne_one payNode
  have g := RKCert.ReviewedNative.RankFlags.finrank_gain_of_steps (acWordZeroSpace A)
    (a := 1) (b := n+1) (by omega) (fun j hj jq => by
      refine lt_of_le_of_ne (acWordZeroSpace_mono A (Nat.le_succ j)) ?_
      intro eq
      have mem : nodes A ∈ acWordZeroSpace A j := by
        rw [← c]
        apply mem_of_invariant_seed (Equiv.refl _) (mat A) (causal_mat strict)
          (nodes A) 1 (acWordZeroSpace A j)
        · intro v hv
          rw [eq]
          exact weightedAdvance j
            (fun n np lim => isUnit_natCast_of_factorial paid np (by omega)) hv
        · intro v hv
          rw [eq]
          exact diag_acWordZeroSpace A j hv
        · rw [eq, c]
          have d := acWordZeroSpace_mono A (by omega : 2 ≤ j+1)
            (monomialStageDefect_mem_acWordZeroSpace A 1)
          convert d using 1
          ext i
          simp [monomialStageDefect, pow_two]
      exact nz (LinearMap.mem_ker.mp (weightedBaseZero ho (by omega) mem)))
  omega

/-- The actual reflected adjoint defect at weight shift `m` and probe power `k`. -/
@[expose] def weightedSeed (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (m k : ℕ) :
    Fin s → K :=
  ((m+k+1 : ℕ) : K) • mat A.transpose (reflectedStageWeight A b k) -
    reflectedStageWeight A b (k+1)

private theorem weightedSeedPair (v : Fin s → K) (k : ℕ) :
    row (weightedSeed A b m k) v =
      ((m+k+1 : ℕ) : K) * reflectedProbe A b 0 k (mat A v) -
        reflectedProbe A b 0 (k+1) v := by
  simp only [row_apply, weightedSeed, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    mat_apply, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, reflectedProbe,
    pow_zero, mul_one]

private theorem weightedSeedAnnih (ho : HasWeightedACWordOrder m r A b)
    (paid : IsUnit ((m+r).factorial : K)) {j k : ℕ} (pay : j+k+2 ≤ r) :
    weightedSeed A b m k ∈ annih (acWordSpace A j) := by
  apply mem_annih.mpr
  have cut : acWordSpace A j ≤ (row (weightedSeed A b m k)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,hd,rfl⟩
    let n := (t.order : ℕ)
    let D := wordBetaDen K (m+k+1) n
    have nt : 0 < n := t.order.pos
    have nd : D ≠ 0 :=
      (ascFactorial_isUnit_of_factorial (s := n) (k := m+k+2) paid nt
        (by dsimp [n]; omega)).ne_zero
    have eo : ((.leaf ◂ t).order : ℕ) = n+1 := by
      simp only [n, order, PNat.add_coe, PNat.one_coe, Nat.add_comm]
    have head : wordBetaDen K (m+k) (n+1) * (n : K) = D := by
      symm
      rw [mul_comm]
      simpa only [D, wordBetaDen, Nat.ascFactorial_succ, Nat.cast_mul, Nat.succ_eq_add_one] using
        congrArg (fun z : ℕ => (z : K)) (Nat.succ_ascFactorial n (m+k+1)).symm
    have u := ho.reflected_probe (ACWordTree.primitive ht) 0 k (by rw [eo]; dsimp [n]; omega)
    rw [eo, Nat.add_zero, normTree_unary, map_smul, smul_eq_mul, ← mul_assoc, head] at u
    have y : D * reflectedProbe A b 0 (k+1) (normTree A t) = wordBetaRise K m (k+1) := by
      simpa only [D, n, Nat.add_zero, Nat.add_assoc] using ho.reflected_probe ht 0 (k+1) (by omega)
    have rise : wordBetaRise K m (k+1) = ((m+k+1 : ℕ) : K) * wordBetaRise K m k := by
      simp only [wordBetaRise, Nat.ascFactorial_succ, Nat.cast_mul, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm]
    have zn : row (weightedSeed A b m k) (normTree A t) = 0 := by
      apply mul_left_cancel₀ nd
      rw [weightedSeedPair, mul_zero, mul_sub, mul_left_comm, u, y, rise, sub_self]
    have raw := ho t ht (by omega)
    rw [normTree, map_smul, smul_eq_mul, ← mul_assoc] at raw
    have unit := isUnit_of_mul_isUnit_right (IsUnit.of_mul_eq_one _ raw)
    rw [normTree, map_smul, smul_eq_mul] at zn
    exact (mul_eq_zero.mp zn).resolve_left unit.ne_zero
  exact fun v hv => LinearMap.mem_ker.mp (cut hv)

private theorem weightedSeedTail (strict : ∀ i j, i ≤ j → A i j = 0)
    {t : Fin s} (L : LastActive b t) {i : Fin s} (hi : t ≤ i) (k : ℕ) :
    weightedSeed A b m k i = -reflectedStageWeight A b (k+1) i := by
  have f : ∀ j, t < j → reflectedStageWeight A b k j = 0 :=
    fun j hj => by simp only [reflectedStageWeight, L.after j hj, zero_mul]
  simp only [weightedSeed, Pi.sub_apply, Pi.smul_apply,
    transpose_tail_zero strict f hi, smul_zero, zero_sub]

private theorem weightedAtLast {s' : ℕ} (n ε : ℕ)
    {B : Matrix (Fin (s'+1)) (Fin (s'+1)) K} {β : Fin (s'+1) → K}
    (ho : HasWeightedACWordOrder m r B β) (paid : IsUnit ((m+r).factorial : K))
    (pay : 2*(n+1)+ε ≤ r) (parity : ε ≤ 1) (level : 1 ≤ n+ε)
    (strict : ∀ i j, i ≤ j → B i j = 0) (live : β (Fin.last s') ≠ 0)
    {a d : ℕ} (aCap : a ≤ 1) (dCap : d ≤ ε)
    (seed : 0 < a → weightedSeed B β m 0 ≠ 0) (anchor : 0 < d → nodes B (Fin.last s') = 1) :
    3*n+1+ε+a+d ≤ s'+1 := by
  let t := Fin.last s'
  have last : LastActive β t := ⟨live, fun i hi => (not_lt_of_ge (Fin.le_last i) hi).elim⟩
  let H : Submodule K (Fin (s'+1) → K) := (coeffEval B (n+1)).range ⊔ acWordZeroSpace B (n+1)
  let D := diag (reflectedClock B)
  let ζ : Fin (s'+1) → K := 0
  let C : ℕ → Submodule K (Fin (s'+1) → K)
    | 0 => K ∙ weightedSeed B β m 0
    | _+1 => K ∙ weightedSeed B β m 1
  let W := adjointFlag B ζ C
  have z : firstSeed B ζ = 0 := by
    have wz (k : ℕ) : reflectedStageWeight B ζ k = 0 := by
      ext i
      simp [ζ, reflectedStageWeight]
    simp only [firstSeed, reflectedStageRow, wz, Matrix.mulVec_zero, smul_zero, sub_zero]
  -- r+1 is the offset index of the dummy zero seed, never an order premise.
  have ann (j q : ℕ) (cut : j+q+2 ≤ r+1) : W q ≤ annih (acWordSpace B j) := by
    refine adjointFlag_annih_of_graded_columns (p := r+1) (b := ζ) (acWordSpace B)
      (mat_acWordSpace B) (one_sub_diag_acWordSpace B)
      (fun _ _ => by rw [z]; exact Submodule.zero_mem _) C ?_ j q cut
    intro l a fee
    cases a with
    | zero =>
      exact (Submodule.span_singleton_le_iff_mem ..).mpr (weightedSeedAnnih ho paid (by omega))
    | succ a =>
      exact (Submodule.span_singleton_le_iff_mem ..).mpr (weightedSeedAnnih ho paid (by omega))
  have one : (1 : Fin (s'+1) → K) ∈ acWordSpace B 0 := by
    simpa using Φ_mem_acWordSpace B (j := 0) ACWordTree.leaf (by decide)
  have w1 : reflectedStageWeight B β 1 = D β := by
    ext i
    simp only [D, diag_apply, reflectedStageWeight, pow_one, mul_comm]
  have w2 : reflectedStageWeight B β (1+1) = D (D β) := by
    ext i
    simp only [D, diag_apply, reflectedStageWeight]
    ring
  have targetRead : row (D β) 1 ≠ 0 := by
    have e := ho.reflected_probe ACWordTree.leaf 0 1
      (by simp only [order, PNat.one_coe, Nat.add_zero]; omega)
    have read : reflectedProbe B β 0 1 (normTree B .leaf) = row (D β) 1 := by
      simp only [normTree_leaf, ← w1, reflectedProbe, pow_zero, mul_one]
    rw [read] at e
    intro nil
    rw [nil, mul_zero] at e
    have nz : ((m+1 : ℕ) : K) ≠ 0 :=
      (isUnit_natCast_of_factorial paid (k := m+1) (by omega) (by omega)).ne_zero
    exact nz (by simpa only [wordBetaRise, Nat.ascFactorial_succ, Nat.add_zero,
      Nat.ascFactorial_zero, Nat.mul_one] using e.symm)
  have gain (j : ℕ) (one_le : 1 ≤ j) (jq : j < n+ε) : W j < W (j+1) := by
    refine lt_of_le_of_ne (adjointFlag_le_succ C j) ?_
    intro eq
    let c : K := ((m+2 : ℕ) : K)/2
    let N := c • mat B.transpose
    have causalN : Causal Fin.revPerm N := by
      intro i v h
      change c * mat B.transpose v i = 0
      rw [causal_transpose strict i v h, mul_zero]
    have hm (v : Fin (s'+1) → K) (hv : v ∈ W j) : N v ∈ W j := by
      change c • mat B.transpose v ∈ W j
      apply (W j).smul_mem c
      rw [eq]
      exact adjointFlag_transpose C j (Submodule.mem_map_of_mem hv)
    have hd (v : Fin (s'+1) → K) (hv : v ∈ W j) : D v ∈ W j := by
      rw [eq]
      exact adjointFlag_clock C j (Submodule.mem_map_of_mem hv)
    have qs : weightedSeed B β m 1 ∈ W j := by
      rw [eq]
      apply adjointFlag_credit C j
      cases j with
      | zero => omega
      | succ j => exact Submodule.mem_span_singleton_self _
    have h2 : (2 : K) ≠ 0 :=
      (isUnit_natCast_of_factorial paid (k := 2) (by decide) (by omega)).ne_zero
    have factor : (2 : K)*c = ((m+2 : ℕ) : K) :=
      (mul_comm _ _).trans (div_mul_cancel₀ _ h2)
    have forced : D β ∈ W j := by
      apply mem_of_invariant_seed Fin.revPerm N causalN (reflectedClock B) β (W j) hm hd
      change (2 : K) • (c • mat B.transpose (D β)) - D (D β) ∈ W j
      rw [smul_smul, factor]
      simpa only [weightedSeed, w1, w2] using qs
    exact targetRead (mem_annih.mp (ann 0 j (by omega) forced) 1 one)
  -- Keep the initial rank even when the terminal coordinate is also marked.
  have initial : a ≤ finrank K (W 1) := by
    by_cases ha : 0 < a
    · have inc : (K ∙ weightedSeed B β m 0) ≤ W 1 := adjointFlag_credit C 0
      have dim := Submodule.finrank_mono inc
      rw [finrank_span_singleton (seed ha)] at dim
      omega
    · omega
  -- At n=0, only ε=1 is allowed and there are no growth steps.
  have room := RKCert.ReviewedNative.RankFlags.finrank_gain_of_steps W
    (a := 1) (b := n+ε) level gain
  have cut : W (n+ε) ≤ annih H := (ann (n+1) (n+ε) (by omega)).trans
    (annih_antitone (acWordMidpoint_le_wordSpace B (q := n+1) (j := n+1) le_rfl))
  have rankH : 2*(n+1) ≤ finrank K H := by
    have mid := ho.midpoint_rank_succ n paid (by omega) (o := 0)
      (fun i => strict 0 i (Fin.zero_le i))
    change finrank K H = _ at mid
    have grow := weightedForward ho paid (n := n) (by omega) (by omega) strict
    omega
  have cap := finrank_annih H
  rw [Fintype.card_fin] at cap
  by_cases hd : 0 < d
  · have clock : nodes B t = 1 := anchor hd
    have endpoint : reflectedClock B t = 0 := by
      change 1 - nodes B t = 0
      rw [clock, sub_self]
    have seedTail (k : ℕ) : weightedSeed B β m k ∈ tailZero t := by
      apply mem_tailZero.mpr
      intro i hi
      rw [weightedSeedTail strict last hi]
      rcases lt_or_eq_of_le hi with lt | rfl
      · simp only [reflectedStageWeight, last.after i lt, zero_mul, neg_zero]
      · simp [reflectedStageWeight, endpoint, pow_succ]
    have bt : ∀ j, C j ≤ tailZero t := by
      intro j
      cases j with
      | zero => exact (Submodule.span_singleton_le_iff_mem ..).mpr (seedTail 0)
      | succ j => exact (Submodule.span_singleton_le_iff_mem ..).mpr (seedTail 1)
    have tail : W (n+ε) ≤ tailZero t := adjointFlag_tail strict z C bt (n+ε)
    have mark : W (n+ε) ≤ zeroAt (annih H) t :=
      fun v hv => mem_zeroAt.mpr ⟨cut hv, mem_tailZero.mp (tail hv) t le_rfl⟩
    have out : coordinate (K := K) t ∉ H :=
      ho.endpoint_out_succ n paid (by omega) (o := 0)
        (fun i => strict 0 i (Fin.zero_le i)) last.live clock
    have debit := finrank_zeroAt_annih H t out
    have le := Submodule.finrank_mono mark
    omega
  · have le := Submodule.finrank_mono cut
    omega

/-- Spend size `2(n+1)+ε` with `ε=0` or `1`. A nonzero first adjoint seed
pays credit `a=1`. At the odd cutoff, a last active clock equal to one pays
credit `d=1` independently. The count is physical positions, not live taps. -/
theorem HasWeightedACWordOrder.last_position_at_least_midpoint_refunds
    (ho : HasWeightedACWordOrder m r A b) (n ε : ℕ) (paid : IsUnit ((m+r).factorial : K))
    (pay : 2*(n+1)+ε ≤ r) (parity : ε ≤ 1) (level : 1 ≤ n+ε)
    (strict : ∀ i j, i ≤ j → A i j = 0) {t : Fin s} (last : LastActive b t)
    {a d : ℕ} (aCap : a ≤ 1) (dCap : d ≤ ε)
    (seed : 0 < a → weightedSeed A b m 0 ≠ 0) (anchor : 0 < d → nodes A t = 1) :
    3*n+1+ε+a+d ≤ t.val+1 := by
  let k := t.val+1
  let hk : k ≤ s := Nat.succ_le_of_lt t.isLt
  have zero (i : Fin s) (hi : k ≤ i.val) : b i = 0 :=
    last.after i (by change t.val < i.val; dsimp [k] at hi; omega)
  have pref : HasWeightedACWordOrder m r (prefixMatrix A hk) (b ∘ Fin.castLE hk) := by
    intro u hu pu
    have same : row (b ∘ Fin.castLE hk) (normTree (prefixMatrix A hk) u) =
        row b (normTree A u) := by
      simp only [normTree, map_smul, smul_eq_mul, row_apply]
      rw [scalar_prefix_lower (fun i j e => strict i j e.le) hk zero]
    rw [same]
    exact ho u hu pu
  have last_i : Fin.castLE hk (Fin.last t.val) = t := Fin.ext rfl
  have clocks (j : Fin k) : nodes (prefixMatrix A hk) j = nodes A (Fin.castLE hk j) :=
    congrFun (prefix_mulVec strict hk (1 : Fin s → K)) j
  have prefSeed (ha : 0 < a) :
      weightedSeed (prefixMatrix A hk) (b ∘ Fin.castLE hk) m 0 ≠ 0 := by
    intro nil
    apply seed ha
    funext i
    by_cases hi : i.val < k
    · let j : Fin k := ⟨i.val, hi⟩
      have ji : Fin.castLE hk j = i := Fin.ext rfl
      have tap : mat (prefixMatrix A hk).transpose (b ∘ Fin.castLE hk) j =
          mat A.transpose b (Fin.castLE hk j) := by
        simp only [mat_apply, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, prefixMatrix,
          Matrix.submatrix_apply, Function.comp_apply]
        exact sum_prefix_zero_tail hk (fun l => A l (Fin.castLE hk j) * b l)
          (fun l hl => by rw [zero l hl, mul_zero])
      have reflect : reflectedClock (prefixMatrix A hk) j = reflectedClock A (Fin.castLE hk j) := by
        change 1 - nodes (prefixMatrix A hk) j = 1 - nodes A (Fin.castLE hk j)
        rw [clocks j]
      have w0 {l : ℕ} (M : Matrix (Fin l) (Fin l) K) (v : Fin l → K) :
          reflectedStageWeight M v 0 = v := by
        funext u
        simp only [reflectedStageWeight, pow_zero, mul_one]
      have same : weightedSeed (prefixMatrix A hk) (b ∘ Fin.castLE hk) m 0 j =
          weightedSeed A b m 0 (Fin.castLE hk j) := by
        simp only [weightedSeed, w0]
        simp only [Pi.sub_apply, Pi.smul_apply, reflectedStageWeight, Function.comp_apply, tap, reflect]
      have read := congrFun nil j
      rw [same, ji] at read
      exact read
    · have after : t < i := by
        change t.val < i.val
        dsimp [k] at hi
        omega
      rw [weightedSeedTail strict last after.le]
      simp only [reflectedStageWeight, last.after i after, zero_mul, neg_zero, Pi.zero_apply]
  apply weightedAtLast n ε pref paid pay parity level (prefix_strict_lower strict hk)
    (by simpa only [Function.comp_apply, last_i] using last.live) aCap dCap prefSeed
  intro hd
  rw [clocks, last_i]
  exact anchor hd

/-- At odd weighted size 2(n+1)+1, the last nonzero output lies at or
after physical position 3(n+1), regardless of the number of live taps. -/
theorem HasWeightedACWordOrder.last_position_at_least_odd_midpoint
    (ho : HasWeightedACWordOrder m r A b) (n : ℕ) (paid : IsUnit ((m+r).factorial : K))
    (pay : 2*(n+1)+1 ≤ r) (strict : ∀ i j, i ≤ j → A i j = 0) {t : Fin s}
    (last : LastActive b t) : 3*(n+1) ≤ t.val+1 := by
  by_cases clock : nodes A t = 1
  · have bound := ho.last_position_at_least_midpoint_refunds n 1 paid pay (by decide) (by omega)
      strict last (a := 0) (d := 1) (by decide) (by decide)
      (fun h => (Nat.lt_irrefl 0 h).elim) (fun _ => clock)
    omega
  · have nonzero : weightedSeed A b m 0 ≠ 0 := by
      intro e
      have q := congrFun e t
      rw [weightedSeedTail strict last le_rfl] at q
      have h : b t * reflectedClock A t = 0 := by
        simpa only [reflectedStageWeight, Pi.zero_apply, Nat.zero_add, pow_one,
          neg_eq_zero] using q
      exact clock (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left last.live)).symm
    have bound := ho.last_position_at_least_midpoint_refunds n 1 paid pay (by decide) (by omega)
      strict last (a := 1) (d := 0) (by decide) (by decide)
      (fun _ => nonzero) (fun h => (Nat.lt_irrefl 0 h).elim)
    omega

/-- Size-nine weighted word order pays twelve *physical positions* through
the last nonzero output coefficient, regardless of how many taps are live. -/
theorem HasWeightedACWordOrder.last_position_at_least_twelve
    (ho : HasWeightedACWordOrder m r A b) (paid : IsUnit ((m+r).factorial : K))
    (pay : 9 ≤ r) (strict : ∀ i j, i ≤ j → A i j = 0) {t : Fin s}
    (last : LastActive b t) : 12 ≤ t.val+1 :=
  ho.last_position_at_least_odd_midpoint 3 paid pay strict last

-- Each genuine transpose hop advances the last possible nonzero input
-- by at least one slot toward the origin.
private theorem transposePow_zero_beyond
    (strict : ∀ i j, i ≤ j → A i j = 0) {t : Fin s} (last : LastActive b t)
    (k : ℕ) {i : Fin s} (after : t.val < i.val+k) :
    ((mat A.transpose ^ k) b) i = 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero]
    change b i = 0
    exact last.after i (by change t.val < i.val; omega)
  | succ k ih =>
    rw [pow_succ']
    change mat A.transpose ((mat A.transpose ^ k) b) i = 0
    refine causal_transpose strict i _ ?_
    intro j hj
    have ij : i.val < j.val := Fin.rev_lt_rev.mp (show j.rev < i.rev from hj)
    exact ih (by omega)

/-- Spend the surplus beyond an odd cutoff as actual transpose taps.
The same factorial then pays the odd midpoint and the physical
last position is at least r+n. -/
theorem HasWeightedACWordOrder.last_position_at_least_size_add_of_odd_cut
    (ho : HasWeightedACWordOrder m r A b) (n : ℕ) (paid : IsUnit ((m+r).factorial : K))
    (pay : 2*(n+1)+1 ≤ r) (strict : ∀ i j, i ≤ j → A i j = 0) {t : Fin s}
    (last : LastActive b t) : r+n ≤ t.val+1 := by
  let cut := 2*(n+1)+1
  let k := r-cut
  have len : cut+k = r := by dsimp [k, cut]; omega
  let v := (mat A.transpose ^ k) b
  have base : HasWeightedACWordOrder m (cut+k) A b := by rwa [len]
  have tap : HasWeightedACWordOrder (m+k) cut A v := base.transpose_pow
  have paidCut : IsUnit ((m+k+cut).factorial : K) := by
    rwa [show m+k+cut = m+r by omega]
  -- The shifted leaf read normalizes the tap to a quadrature of size one.
  let d := wordBetaDen K (m+k) 1
  have mass : d * row v 1 = 1 := by
    simpa only [d, order, PNat.one_coe, normTree_leaf] using
      tap .leaf ACWordTree.leaf (by dsimp [cut]; omega)
  have dn := (IsUnit.of_mul_eq_one _ mass).ne_zero
  have quad : HasQuadratureOrder 1 (d • v) (nodes A) := by
    intro j hj
    have hz : j = 0 := by omega
    subst j
    change ((1 : ℕ) : K) * ((d • v) ⬝ᵥ (nodes A)^0) = 1
    rw [Nat.cast_one, one_mul, pow_zero, smul_dotProduct, smul_eq_mul, ← row_apply]
    exact mass
  obtain ⟨u, live⟩ := exists_lastActive_of_quadrature (A := A) quad (by decide)
  have lastTap : LastActive v u := by
    constructor
    · intro e
      apply live.live
      change d * v u = 0
      rw [e, mul_zero]
    · intro i hi
      exact (mul_eq_zero.mp (show d * v i = 0 from live.after i hi)).resolve_left dn
  have short := tap.last_position_at_least_odd_midpoint n paidCut le_rfl strict lastTap
  have support : u.val+k ≤ t.val := by
    by_contra bad
    exact lastTap.live (transposePow_zero_beyond strict last k (by omega))
  change 2*(n+1)+1+k = r at len
  omega

/-- Weighted word order through size `r ≥ 9` needs `r+3` physical
positions through the last live output. Spend `r-9` levels as actual
transpose taps, then apply the fixed size-nine count. -/
theorem HasWeightedACWordOrder.last_position_at_least_size_add_three
    (ho : HasWeightedACWordOrder m r A b) (paid : IsUnit ((m+r).factorial : K))
    (pay : 9 ≤ r) (strict : ∀ i j, i ≤ j → A i j = 0) {t : Fin s}
    (last : LastActive b t) : r+3 ≤ t.val+1 :=
  ho.last_position_at_least_size_add_of_odd_cut 3 paid pay strict last

end RKResearch.Certified.Graded
