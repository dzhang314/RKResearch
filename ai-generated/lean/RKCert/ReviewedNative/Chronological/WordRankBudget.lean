module

public import RKCert.ReviewedNative.ACWordDIRKUniform
import RKCert.ReviewedNative.Chronological.WordRankStep
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A common stage bound from the two physical word flags -/

namespace RKResearch.Certified.Graded

open RKResearch Module Reverse

/-- First grade at which the k-th dimension is forced in each step.
The seven-row test saves one grade in the strict second layer. -/
def wordRankThreshold (e k : ℕ) : ℕ :=
  if e = 1 ∧ k = 2 then 6 else 2*k*(k-e) + k + e

local notation "layerCharge" threshold:arg m:arg j:arg =>
  ∑ k ∈ Finset.Icc 1 m, (j+1 - threshold k)

/-- Contribution of the first m layers through grade j. No monotonicity
of the thresholds is needed: the activated layers at a step are distinct
positive integers bounded by the actual rank gain. -/
def wordRankCharge (e m j : ℕ) : ℕ :=
  layerCharge (wordRankThreshold e) m j

/-- Before grade six, only the first layer can be active. -/
theorem wordRankCharge_small {e j : ℕ} (gap : e ≤ 1) (m : ℕ) (early : j ≤ 5) :
    wordRankCharge e m j ≤ j+e-2 := by
  by_cases h : m = 0
  · simp [h, wordRankCharge]
  unfold wordRankCharge
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
  · unfold wordRankThreshold
    split <;> omega
  · intro k hk ne
    have pos := (Finset.mem_Icc.mp hk).1
    have := Nat.mul_le_mul (show 4 ≤ 2*k by omega) (show 1 ≤ k-e by omega)
    unfold wordRankThreshold
    split <;> omega

/-- Accumulate a paid rank step without making its proof depend on the rate schedule. -/
private theorem accumulate (D : ℕ → ℕ) (mono : ∀ n, D n ≤ D (n+1))
    (threshold : ℕ → ℕ) {m t J p : ℕ} (le : t ≤ J) (cut : J+1 ≤ p/2)
    (step : ∀ n k, 0 < k → n+2 ≤ p/2 → threshold k ≤ n+2 → D n + k ≤ D (n+1)) :
    D t + layerCharge threshold m (J+1) ≤ D J + layerCharge threshold m (t+1) := by
  induction J,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have old := ih (by omega)
    let S := (Finset.Icc 1 m).filter fun k => threshold k ≤ j+2
    have update : layerCharge threshold m (j+1+1) = layerCharge threshold m (j+1) + S.card := by
      unfold S
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      split <;> omega
    have sub : S ⊆ Finset.Icc 1 (D (j+1) - D j) := by
      intro k hk
      obtain ⟨mem, act⟩ := Finset.mem_filter.mp hk
      have pos := (Finset.mem_Icc.mp mem).1
      have := step j k pos (by omega) act
      exact Finset.mem_Icc.mpr ⟨pos, by omega⟩
    have hc := Finset.card_le_card sub
    rw [Nat.card_Icc] at hc
    rw [update]
    have := mono j
    omega

private theorem scheduled_step {P : ℕ → ℕ → Prop} {e p n k : ℕ}
    (gap : e ≤ 1) (pos : 0 < k) (cut : n+2 ≤ p/2) (act : wordRankThreshold e k ≤ n+2)
    (step : ∀ n d k, 0 < d → 2*k*(k-e) + k + e ≤ d+1 → 2*d ≤ p → n+1+d ≤ p →
      (d ≤ n+1 ∨ e = 1 ∧ d = 6 ∧ k = 2 ∧ n = 4) → P n k) : P n k := by
  let d := 2*k*(k-e) + k + e - 1
  have grade : d ≤ n+1 ∨ e = 1 ∧ d = 6 ∧ k = 2 ∧ n = 4 := by
    unfold wordRankThreshold at act
    unfold d
    split at act
    · rename_i hc
      obtain ⟨rfl,rfl⟩ := hc
      omega
    · omega
  have hd : 0 < d := by
    unfold d
    by_cases he : e = 0
    · have := Nat.mul_le_mul (show 2 ≤ 2*k by omega) (show 1 ≤ k-e by omega)
      omega
    · omega
  exact step n d k hd (by unfold d; omega) (by omega) (by omega) grade

private theorem backward_charge_of_schedule {K : Type*} [Field K] {s p e : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (hp : 4 ≤ p) (threshold : ℕ → ℕ) (m : ℕ)
    (early : layerCharge threshold m (p%2-e+1) = 0)
    (step : ∀ n k, 0 < k → n+2 ≤ p/2 → threshold k ≤ n+2 →
      finrank K (primitiveBack A b n) + k ≤ finrank K (primitiveBack A b (n+1))) :
    finrank K (primitiveBack A b (p%2-e)) + layerCharge threshold m ((p-1)/2) ≤
      finrank K (primitiveBack A b ((p-1)/2-1)) := by
  have rear := accumulate (fun n => finrank K (primitiveBack A b n))
    (fun n => Submodule.finrank_mono (adjointFlag_le_succ (monomialCredit A b) n))
    threshold (p:=p) (m:=m) (t:=p%2-e) (J:=(p-1)/2-1) (by omega) (by omega) step
  rw [show (p-1)/2-1+1 = (p-1)/2 by omega, early, Nat.add_zero] at rear
  exact rear

private theorem old_word_step {K : Type*} [Field K] {s p e n k : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (pos : 0 < k) (cut : n+2 ≤ p/2) (act : wordRankThreshold e k ≤ n+2) :
    finrank K (acWordZeroSpace A (n+1)) + k ≤ finrank K (acWordZeroSpace A (n+2)) ∧
    finrank K (primitiveBack A b n) + k ≤ finrank K (primitiveBack A b (n+1)) :=
  scheduled_step (n:=n) (k:=k) gap pos cut act (fun _ _ _ => h.two_sided_rank_step gap tri)

private theorem two_sided_of_schedule {K : Type*} [Field K] {s p e : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (hp : 4 ≤ p) (threshold : ℕ → ℕ) (m : ℕ)
    (early : layerCharge threshold m (1-e+1) = 0 ∧
      layerCharge threshold m (p%2-e+1) = 0)
    (step : ∀ n k, 0 < k → n+2 ≤ p/2 → threshold k ≤ n+2 →
      finrank K (acWordZeroSpace A (n+1)) + k ≤ finrank K (acWordZeroSpace A (n+2)) ∧
      finrank K (primitiveBack A b n) + k ≤ finrank K (primitiveBack A b (n+1))) :
    (p+1)/2 + 1 + layerCharge threshold m (p/2) + layerCharge threshold m ((p-1)/2) ≤ s := by
  have front := accumulate (fun n => finrank K (acWordZeroSpace A (n+1)))
    (fun _ => Submodule.finrank_mono (acWordZeroSpace_mono A (Nat.le_succ _)))
    threshold (p:=p) (m:=m) (t:=1-e) (J:=p/2-1) (by omega) (by omega)
    (fun n k pos cut act => (step n k pos cut act).1)
  rw [show p/2-1+1 = p/2 by omega, early.1, Nat.add_zero] at front
  have rear := backward_charge_of_schedule (A:=A) (b:=b) (e:=e) hp threshold m early.2
    (fun n k pos cut act => (step n k pos cut act).2)
  have mid := h.physical_rank_budget (q:=p/2) (n:=(p-1)/2-1) (r:=p%2) gap tri
    (by omega) (by omega) (by omega) (by omega)
  omega

/-- Both parities, arbitrary field, linear word conditions only. The
cutoffs are floor(p/2) and floor((p−1)/2) in the physical tableau. -/
theorem HasACWordOrder.two_sided_stages_field {K : Type*} [Field K] {s p e : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (hp : 4 ≤ p) (m : ℕ) :
    (p+1)/2 + 1 + wordRankCharge e m (p/2) + wordRankCharge e m ((p-1)/2) ≤ s := by
  refine two_sided_of_schedule h gap tri hp (wordRankThreshold e) m ?_ ?_
  · change wordRankCharge e m (1-e+1) = 0 ∧ wordRankCharge e m (p%2-e+1) = 0
    have hf := wordRankCharge_small gap m (j:=1-e+1) (by omega)
    have hb := wordRankCharge_small gap m (j:=p%2-e+1) (by omega)
    omega
  · exact fun _ _ => old_word_step h gap tri

local notation "dirkDoubleGainThreshold" =>
  (fun k : ℕ => ite (k = 2) 8 (wordRankThreshold 0 k))

/-- DIRK word charge when a separate argument supplies the rank jump
from physical grade seven. -/
def dirkDoubleGainWordCharge (m j : ℕ) : ℕ :=
  layerCharge dirkDoubleGainThreshold m j

private theorem dirkDoubleGainWordCharge_small (m j : ℕ) (early : j ≤ 2) :
    dirkDoubleGainWordCharge m j = 0 := by
  unfold dirkDoubleGainWordCharge
  apply Finset.sum_eq_zero
  intro k hk
  have pos := (Finset.mem_Icc.mp hk).1
  by_cases h : k = 2
  · simp [h]
    omega
  · simp [h, wordRankThreshold]
    have := Nat.mul_le_mul (show 2 ≤ 2*k by omega) (show 1 ≤ k by omega)
    omega

private theorem dirk_double_gain_step {K : Type*} [Field K] {s p n k : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (tri : ∀ i j, i.val < j.val + 0 → A i j = 0)
    (extra : 6 ≤ n → n ≤ 7 →
      finrank K (acWordZeroSpace A (n+1)) + 2 ≤ finrank K (acWordZeroSpace A (n+2)) ∧
      finrank K (primitiveBack A b n) + 2 ≤ finrank K (primitiveBack A b (n+1)))
    (pos : 0 < k) (cut : n+2 ≤ p/2) (act : dirkDoubleGainThreshold k ≤ n+2) :
    finrank K (acWordZeroSpace A (n+1)) + k ≤ finrank K (acWordZeroSpace A (n+2)) ∧
    finrank K (primitiveBack A b n) + k ≤ finrank K (primitiveBack A b (n+1)) := by
  by_cases h₂ : k = 2
  · subst k
    by_cases old : wordRankThreshold 0 2 ≤ n+2
    · exact old_word_step h (e:=0) (by decide) tri pos cut old
    · simp at act
      simp [wordRankThreshold] at old
      exact extra (by omega) (by omega)
  · simp [h₂] at act
    exact old_word_step h (e:=0) (by decide) tri pos cut act

/-- Count the DIRK stages from a **supplied** double gain on each
interior step. This theorem does not prove that rank gain. The
forward word flag has grade n+1; the reverse flag starts at D₁. -/
theorem HasACWordOrder.dirk_two_sided_stages_field_of_double_gain {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (tri : A.IsLowerTriangular) (hp : 4 ≤ p) (m : ℕ)
    (doubleGain : ∀ n, 6 ≤ n → n ≤ 7 → n+7 ≤ p →
      finrank K (acWordZeroSpace A (n+1)) + 2 ≤ finrank K (acWordZeroSpace A (n+2)) ∧
      finrank K (primitiveBack A b n) + 2 ≤ finrank K (primitiveBack A b (n+1))) :
    (p+1)/2 + 1 + dirkDoubleGainWordCharge m (p/2) +
      dirkDoubleGainWordCharge m ((p-1)/2) ≤ s := by
  have htri : ∀ i j, i.val < j.val + 0 → A i j = 0 := fun _ _ lt => tri lt
  refine two_sided_of_schedule h (e:=0) (by decide) htri hp dirkDoubleGainThreshold m
    ⟨dirkDoubleGainWordCharge_small m (1-0+1) (by omega),
      dirkDoubleGainWordCharge_small m (p%2-0+1) (by omega)⟩ ?_
  exact fun n _ pos cut act =>
    dirk_double_gain_step h htri (fun lo hi => doubleGain n lo hi (by omega)) pos cut act

/-- Charge the second DIRK layer from grade seven rather than eight.
The earlier contribution is a cumulative credit, not a rank step. -/
def dirkCumulativeWordCharge (m j : ℕ) : ℕ :=
  dirkDoubleGainWordCharge m j + if 2 ≤ m ∧ 7 ≤ j then 1 else 0

private theorem dirkDoubleGainWordCharge_through_seven (m j : ℕ) (hj : j ≤ 7) :
    dirkDoubleGainWordCharge m j = if m = 0 then 0 else j-2 := by
  by_cases hm : m = 0
  · simp [hm,dirkDoubleGainWordCharge]
  simp only [hm,ite_false]
  unfold dirkDoubleGainWordCharge
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
  · change j+1-3 = j-2
    omega
  · intro k hk ne
    have pos := (Finset.mem_Icc.mp hk).1
    have ge : 8 ≤ dirkDoubleGainThreshold k := by
      have mul := Nat.mul_le_mul (show 4 ≤ 2*k by omega) (show 2 ≤ k by omega)
      by_cases h₂ : k = 2
      · simp [h₂]
      · simp [h₂, wordRankThreshold]
        omega
    exact Nat.sub_eq_zero_of_le (by omega)

private theorem dirk_charge_five_to_seven (m : ℕ) :
    dirkDoubleGainWordCharge m 7 ≤ dirkDoubleGainWordCharge m 5 + 2 := by
  rw [dirkDoubleGainWordCharge_through_seven m 7 (by decide),
    dirkDoubleGainWordCharge_through_seven m 5 (by decide)]
  split <;> omega

private theorem dirk_cumulative_charge (D : ℕ → ℕ) (mono : ∀ n, D n ≤ D (n+1))
    {m t J p : ℕ} (early : t ≤ 1) (le : t ≤ J) (cut : J+1 ≤ p/2)
    (block : 6 ≤ J → D 4 + 3 ≤ D 6)
    (step : ∀ n k, 0 < k → n+2 ≤ p/2 → dirkDoubleGainThreshold k ≤ n+2 →
      D n + k ≤ D (n+1)) :
    D t + dirkCumulativeWordCharge m (J+1) ≤ D J := by
  have zero := dirkDoubleGainWordCharge_small m (t+1) (by omega)
  unfold dirkCumulativeWordCharge
  by_cases reach : 6 ≤ J
  · have before := accumulate D mono dirkDoubleGainThreshold (p:=p) (m:=m) (t:=t) (J:=4)
      (by omega) (by omega) step
    have after := accumulate D mono dirkDoubleGainThreshold (p:=p) (m:=m) (t:=6) (J:=J)
      reach cut step
    change D t + dirkDoubleGainWordCharge m 5 ≤ D 4 + dirkDoubleGainWordCharge m (t+1)
      at before
    change D 6 + dirkDoubleGainWordCharge m (J+1) ≤ D J + dirkDoubleGainWordCharge m 7 at after
    have := dirk_charge_five_to_seven m
    have paid := block reach
    split <;> omega
  · have base := accumulate D mono dirkDoubleGainThreshold (p:=p) (m:=m) le cut step
    change D t + dirkDoubleGainWordCharge m (J+1) ≤ D J + dirkDoubleGainWordCharge m (t+1)
      at base
    split <;> omega

/-- Conditional word-stage count. The grade-five to grade-seven gains
and the later double steps are explicit inputs, not conclusions of this
theorem. In the reverse flag, index n has physical grade n+1. -/
theorem HasACWordOrder.dirk_two_sided_stages_field_of_cumulative_gain
    {K : Type*} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (tri : A.IsLowerTriangular) (hp : 14 ≤ p) (m : ℕ)
    (block : finrank K (acWordZeroSpace A 5) + 3 ≤ finrank K (acWordZeroSpace A 7) ∧
      (15 ≤ p → finrank K (primitiveBack A b 4) + 3 ≤ finrank K (primitiveBack A b 6)))
    (doubleGain : ∀ n, 6 ≤ n → n ≤ 7 → n+2 ≤ p/2 →
      finrank K (acWordZeroSpace A (n+1)) + 2 ≤ finrank K (acWordZeroSpace A (n+2)) ∧
      finrank K (primitiveBack A b n) + 2 ≤ finrank K (primitiveBack A b (n+1))) :
    (p+1)/2 + 1 + dirkCumulativeWordCharge m (p/2) +
      dirkCumulativeWordCharge m ((p-1)/2) ≤ s := by
  have htri : ∀ i j, i.val < j.val + 0 → A i j = 0 := fun _ _ lt => tri lt
  have front := dirk_cumulative_charge (fun n => finrank K (acWordZeroSpace A (n+1)))
    (fun _ => Submodule.finrank_mono (acWordZeroSpace_mono A (Nat.le_succ _)))
    (p:=p) (m:=m) (t:=1) (J:=p/2-1) (by decide) (by omega) (by omega) (fun _ => block.1)
    (fun n _ pos cut act => (dirk_double_gain_step h htri (fun lo hi => doubleGain n lo hi cut) pos cut act).1)
  have rear := dirk_cumulative_charge (fun n => finrank K (primitiveBack A b n))
    (fun n => Submodule.finrank_mono (adjointFlag_le_succ (monomialCredit A b) n))
    (p:=p) (m:=m) (t:=p%2) (J:=(p-1)/2-1) (by omega) (by omega) (by omega) (fun reach => block.2 (by omega))
    (fun n _ pos cut act => (dirk_double_gain_step h htri (fun lo hi => doubleGain n lo hi cut) pos cut act).2)
  rw [show p/2-1+1 = p/2 by omega] at front
  rw [show (p-1)/2-1+1 = (p-1)/2 by omega] at rear
  have mid := h.physical_rank_budget (q:=p/2) (n:=(p-1)/2-1) (e:=0) (r:=p%2)
    (by decide) htri (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.sub_zero, Nat.reduceAdd] at front mid
  omega

/-- One more nonoverlapping early credit lowers the second threshold
from seven to six. Later layer thresholds are unchanged. -/
def dirkGradeSixWordCharge (m j : ℕ) : ℕ :=
  dirkCumulativeWordCharge m j + if 2 ≤ m ∧ 6 ≤ j then 1 else 0

/-- Accumulate any later DIRK schedule while retaining both
proved early credits and their original nonoverlap. -/
def dirkGradeSixScheduledWordCharge (threshold : ℕ → ℕ) (m j : ℕ) : ℕ :=
  layerCharge threshold m j + (if 2≤m ∧ 7≤j then 1 else 0) +
    (if 2≤m ∧ 6≤j then 1 else 0)

/-- Replace one initial block by its proved cumulative gain. A flag
cut off at grade six pays the 3→6 block; a longer flag pays 3→7
instead. In particular the extensions are not charged independently. -/
private theorem dirk_grade_six_charge_for_schedule (threshold : ℕ → ℕ) (D : ℕ → ℕ) (mono : ∀ n, D n ≤ D (n+1))
    {m t J p : ℕ} (early : t ≤ 1) (le : t ≤ J) (cut : J+1 ≤ p/2)
    (shape : ∀ j≤7, layerCharge threshold m j = if m=0 then 0 else j-2)
    (atSix : D 2+4 ≤ D 5) (atSeven : D 2+6 ≤ D 6)
    (step : ∀ n k, 0 < k → n+2 ≤ p/2 → threshold k ≤ n+2 →
      D n+k ≤ D (n+1)) :
    D t + dirkGradeSixScheduledWordCharge threshold m (J+1) ≤ D J := by
  have zero : layerCharge threshold m (t+1)=0 := by
    rw [shape _ (by omega)]
    split <;> omega
  unfold dirkGradeSixScheduledWordCharge
  by_cases reach : 5 ≤ J
  · let k := if 6 ≤ J then 6 else 5
    let bonus := if 6 ≤ J then 6 else 4
    have block : D 2+bonus ≤ D k := by
      by_cases more : 6 ≤ J
      · simpa [more,k,bonus] using atSeven
      · simpa [more,k,bonus] using atSix
    have start := accumulate D mono threshold (p:=p) (m:=m) (t:=t) (J:=2)
      (by omega) (by omega) step
    have finish := accumulate D mono threshold (p:=p) (m:=m) (t:=k) (J:=J)
      (by dsimp only [k]; split <;> omega) cut step
    change D t+layerCharge threshold m 3 ≤ D 2+layerCharge threshold m (t+1) at start
    change D k+layerCharge threshold m (J+1) ≤ D J+layerCharge threshold m (k+1) at finish
    have paid : layerCharge threshold m (k+1)+(if 2 ≤ m ∧ 7 ≤ J+1 then 1 else 0)+
        (if 2 ≤ m ∧ 6 ≤ J+1 then 1 else 0) ≤ layerCharge threshold m 3+bonus := by
      rw [shape (k+1) (by dsimp only [k]; split <;> omega),
        shape 3 (by decide)]
      by_cases more : 6 ≤ J <;> simp [k,bonus,more] <;> split_ifs <;> omega
    omega
  · have ordinary := accumulate D mono threshold (p:=p) (m:=m) (t:=t) (J:=J) le cut step
    change D t+layerCharge threshold m (J+1) ≤ D J+layerCharge threshold m (t+1) at ordinary
    have h₇ : ¬ (2 ≤ m ∧ 7 ≤ J+1) := by omega
    have h₆ : ¬ (2 ≤ m ∧ 6 ≤ J+1) := by omega
    simp only [h₇,h₆,ite_false]
    omega

/-- Count the threshold-six schedule once the two native cumulative
blocks in each flag and the later double steps have been proved. -/
theorem HasACWordOrder.dirk_two_sided_stages_field_of_grade_six_schedule
    {K : Type*} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (tri : A.IsLowerTriangular) (hp : 12 ≤ p) (m : ℕ) (threshold : ℕ → ℕ)
    (shape : ∀ j≤7, layerCharge threshold m j = if m=0 then 0 else j-2)
    (frontBlock : finrank K (acWordZeroSpace A 3)+4 ≤ finrank K (acWordZeroSpace A 6) ∧
      finrank K (acWordZeroSpace A 3)+6 ≤ finrank K (acWordZeroSpace A 7))
    (rearBlock : finrank K (primitiveBack A b 2)+4 ≤ finrank K (primitiveBack A b 5) ∧
      finrank K (primitiveBack A b 2)+6 ≤ finrank K (primitiveBack A b 6))
    (step : ∀ n k, 0<k → n+2≤p/2 → threshold k≤n+2 →
      finrank K (acWordZeroSpace A (n+1))+k ≤ finrank K (acWordZeroSpace A (n+2)) ∧
      finrank K (primitiveBack A b n)+k ≤ finrank K (primitiveBack A b (n+1))) :
    (p+1)/2+1+dirkGradeSixScheduledWordCharge threshold m (p/2)+dirkGradeSixScheduledWordCharge threshold m ((p-1)/2) ≤ s := by
  have htri : ∀ i j, i.val < j.val+0 → A i j = 0 := fun i j lt => tri lt
  have front := dirk_grade_six_charge_for_schedule threshold (fun n => finrank K (acWordZeroSpace A (n+1)))
    (fun _ => Submodule.finrank_mono (acWordZeroSpace_mono A (Nat.le_succ _)))
    (p:=p) (m:=m) (t:=1) (J:=p/2-1) (by decide) (by omega) (by omega)
    shape frontBlock.1 frontBlock.2
    (fun n k pos cut act => (step n k pos cut act).1)
  have rear := dirk_grade_six_charge_for_schedule threshold (fun n => finrank K (primitiveBack A b n))
    (fun n => Submodule.finrank_mono (adjointFlag_le_succ (monomialCredit A b) n))
    (p:=p) (m:=m) (t:=p%2) (J:=(p-1)/2-1) (by omega) (by omega) (by omega)
    shape rearBlock.1 rearBlock.2
    (fun n k pos cut act => (step n k pos cut act).2)
  rw [show p/2-1+1 = p/2 by omega] at front
  rw [show (p-1)/2-1+1 = (p-1)/2 by omega] at rear
  have mid := h.physical_rank_budget (q:=p/2) (n:=(p-1)/2-1) (e:=0) (r:=p%2)
    (by decide) htri (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.sub_zero, Nat.reduceAdd] at front mid
  omega

/-- Count the threshold-six schedule once the two native cumulative
blocks in each flag and the later double steps have been proved. -/
theorem HasACWordOrder.dirk_two_sided_stages_field_of_grade_six_blocks
    {K : Type*} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (tri : A.IsLowerTriangular) (hp : 12 ≤ p) (m : ℕ)
    (frontBlock : finrank K (acWordZeroSpace A 3)+4 ≤ finrank K (acWordZeroSpace A 6) ∧
      finrank K (acWordZeroSpace A 3)+6 ≤ finrank K (acWordZeroSpace A 7))
    (rearBlock : finrank K (primitiveBack A b 2)+4 ≤ finrank K (primitiveBack A b 5) ∧
      finrank K (primitiveBack A b 2)+6 ≤ finrank K (primitiveBack A b 6))
    (doubleGain : ∀ n, 6 ≤ n → n ≤ 7 → n+2 ≤ p/2 →
      finrank K (acWordZeroSpace A (n+1))+2 ≤ finrank K (acWordZeroSpace A (n+2)) ∧
      finrank K (primitiveBack A b n)+2 ≤ finrank K (primitiveBack A b (n+1))) :
    (p+1)/2+1+dirkGradeSixWordCharge m (p/2)+dirkGradeSixWordCharge m ((p-1)/2) ≤ s := by
  have htri : ∀ i j, i.val < j.val + 0 → A i j = 0 := fun _ _ lt => tri lt
  exact h.dirk_two_sided_stages_field_of_grade_six_schedule tri hp m dirkDoubleGainThreshold
    (dirkDoubleGainWordCharge_through_seven m) frontBlock rearBlock
    (fun _ _ pos cut act => dirk_double_gain_step h htri (fun lo hi => doubleGain _ lo hi cut) pos cut act)


/-- Pass to one residue field before using the rank argument. Set e=0
for arbitrary lower triangular matrices and e=1 for strict ones. -/
theorem HasACWordOrder.two_sided_stages {R : Type*} [CommRing R] [Nontrivial R] {s p e : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasACWordOrder p A b) (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (hp : 4 ≤ p) (m : ℕ) :
    (p+1)/2 + 1 + wordRankCharge e m (p/2) + wordRankCharge e m ((p-1)/2) ≤ s := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  exact (h.map f).two_sided_stages_field gap
    (fun i j lt => by change f (A i j) = 0; rw [tri i j lt, map_zero]) hp m

/-- Ordinary strict order retains any measured forward surplus through
the middle, with the same backward charge as the word theorem. -/
theorem erk_two_sided_of_rank {K : Type*} [Field K] {s p t : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b)
    (hp : 4 ≤ p) (paid : t+1 ≤ p/2) (m : ℕ) :
    (p+1)/2 + 1 + wordRankCharge 1 m (p/2) + wordRankCharge 1 m ((p-1)/2) +
      finrank K (zeroSpace A (t+1)) ≤ s + wordRankCharge 1 m (t+1) := by
  have h : HasACWordOrder p A b := fun u _ => ho u
  have tri : ∀ i j, i.val < j.val + 1 → A i j = 0 :=
    fun i j lt => strict i j (Nat.le_of_lt_succ lt)
  have front : finrank K (zeroSpace A (t+1)) + wordRankCharge 1 m (p/2) ≤
      finrank K (zeroSpace A (p/2)) + wordRankCharge 1 m (t+1) := by
    have z := accumulate (fun n => finrank K (zeroSpace A (n+1)))
      (fun _ => Submodule.finrank_mono (zeroSpace_mono A (Nat.le_succ _)))
      (wordRankThreshold 1) (p:=p) (m:=m) (t:=t) (J:=p/2-1) (by omega) (by omega)
      (fun n k pos cut act => scheduled_step
        (P:=fun j r => finrank K (zeroSpace A (j+1)) + r ≤ finrank K (zeroSpace A (j+2)))
        le_rfl pos cut act
        (fun n d k _ w sq pay gr => h.forward_rank_step (n:=n) (d:=d) (k:=k) le_rfl tri
          w sq pay gr (zeroSpace_mono A (Nat.le_succ _)) (mat_zeroSpace ho _ (by omega))
          (diag_zeroSpace A _) (fun _ hi => probe_zeroSpace ho (by omega))
          (fun l hl => zeroSpace_mono A (by omega) (monomialStageDefect_mem A l))))
    rw [show p/2-1+1 = p/2 by omega] at z
    exact z
  have rear := backward_charge_of_schedule (A:=A) (b:=b) (e:=1) hp
    (wordRankThreshold 1) m
    (by have := wordRankCharge_small (e:=1) le_rfl m (j:=p%2-1+1) (by omega)
        change wordRankCharge 1 m (p%2-1+1) = 0
        omega)
    (fun _ _ pos cut act => (old_word_step h le_rfl tri pos cut act).2)
  rw [show p%2-1 = 0 by omega] at rear
  let n := (p-1)/2-1
  change finrank K (primitiveBack A b 0) + wordRankCharge 1 m ((p-1)/2) ≤
    finrank K (primitiveBack A b n) at rear
  obtain ⟨i,L⟩ := exists_lastActive ho (by omega)
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
    have dim := explicit_midpoint_rank_eq strict ho (q:=p/2) (by omega) (by omega)
    have cut := primitiveBack_annih ho (p/2) n (by unfold n; omega)
    have cap := finrank_annih (treeSpace A (p/2))
    rw [Fintype.card_fin] at cap
    have room := Submodule.finrank_mono cut
    by_cases z : p%2 = 0 ∨ 0 < finrank K (primitiveBack A b 0)
    · omega
    have first : firstSeed A b = 0 := by
      by_contra nz
      have : finrank K (primitiveBack A b 0) = 1 := first_dim_one nz
      omega
    have out := endpoint_coordinate_out strict ho (q:=p/2) (by omega) i L.live
      (L.node_eq_one strict first)
    have inc : primitiveBack A b n ≤ zeroAt (annih (treeSpace A (p/2))) i :=
      fun _ hv => mem_zeroAt.mpr ⟨cut hv, mem_tailZero.mp
        (L.primitiveBack_tail strict first n hv) i le_rfl⟩
    have marked := finrank_zeroAt_annih (treeSpace A (p/2)) i out
    have := Submodule.finrank_mono inc
    omega

end RKResearch.Certified.Graded
