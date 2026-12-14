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

/-- Contribution of the first m layers through grade j. No monotonicity
of the thresholds is needed: the activated layers at a step are distinct
positive integers bounded by the actual rank gain. -/
def wordRankCharge (e m j : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 m, (j+1 - wordRankThreshold e k)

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

private theorem accumulate (D : ℕ → ℕ) (mono : ∀ n, D n ≤ D (n+1))
    {e m t J p : ℕ} (gap : e ≤ 1) (le : t ≤ J) (cut : J+1 ≤ p/2)
    (step : ∀ n d k, 0 < d → 2*k*(k-e) + k + e ≤ d+1 → 2*d ≤ p → n+1+d ≤ p →
      (d ≤ n+1 ∨ e = 1 ∧ d = 6 ∧ k = 2 ∧ n = 4) → D n + k ≤ D (n+1)) :
    D t + wordRankCharge e m (J+1) ≤ D J + wordRankCharge e m (t+1) := by
  induction J,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have old := ih (by omega)
    let S := (Finset.Icc 1 m).filter fun k => wordRankThreshold e k ≤ j+2
    have update : wordRankCharge e m (j+1+1) = wordRankCharge e m (j+1) + S.card := by
      unfold wordRankCharge S
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      split <;> omega
    have sub : S ⊆ Finset.Icc 1 (D (j+1) - D j) := by
      intro k hk
      obtain ⟨mem, act⟩ := Finset.mem_filter.mp hk
      have pos := (Finset.mem_Icc.mp mem).1
      let d := 2*k*(k-e) + k + e - 1
      have grade : d ≤ j+1 ∨ e = 1 ∧ d = 6 ∧ k = 2 ∧ j = 4 := by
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
      have := step j d k hd (by unfold d; omega) (by omega) (by omega) grade
      exact Finset.mem_Icc.mpr ⟨pos, by omega⟩
    have hc := Finset.card_le_card sub
    rw [Nat.card_Icc] at hc
    rw [update]
    have := mono j
    omega

private theorem backward_charge {K : Type*} [Field K] {s p e : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (hp : 4 ≤ p) (m : ℕ) :
    finrank K (primitiveBack A b (p%2-e)) + wordRankCharge e m ((p-1)/2) ≤
      finrank K (primitiveBack A b ((p-1)/2-1)) := by
  have rear := accumulate (fun n => finrank K (primitiveBack A b n))
    (fun n => Submodule.finrank_mono (adjointFlag_le_succ (monomialCredit A b) n))
    (p:=p) (m:=m) (t:=p%2-e) (J:=(p-1)/2-1) gap (by omega) (by omega)
    (fun _ _ _ hd w sq pay gr => (h.two_sided_rank_step gap tri hd w sq pay gr).2)
  rw [show (p-1)/2-1+1 = (p-1)/2 by omega] at rear
  have := wordRankCharge_small gap m (j:=p%2-e+1) (by omega)
  omega

/-- Both parities, arbitrary field, linear word conditions only. The
cutoffs are floor(p/2) and floor((p−1)/2) in the physical tableau. -/
theorem HasACWordOrder.two_sided_stages_field {K : Type*} [Field K] {s p e : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (hp : 4 ≤ p) (m : ℕ) :
    (p+1)/2 + 1 + wordRankCharge e m (p/2) + wordRankCharge e m ((p-1)/2) ≤ s := by
  have front := accumulate (fun n => finrank K (acWordZeroSpace A (n+1)))
    (fun _ => Submodule.finrank_mono (acWordZeroSpace_mono A (Nat.le_succ _)))
    (p:=p) (m:=m) (t:=1-e) (J:=p/2-1) gap (by omega) (by omega)
    (fun _ _ _ hd w sq pay gr => (h.two_sided_rank_step gap tri hd w sq pay gr).1)
  rw [show p/2-1+1 = p/2 by omega] at front
  have := wordRankCharge_small gap m (j:=1-e+1) (by omega)
  have rear := backward_charge h gap tri hp m
  have mid := h.physical_rank_budget (q:=p/2) (n:=(p-1)/2-1) (r:=p%2) gap tri
    (by omega) (by omega) (by omega) (by omega)
  omega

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
  have front := accumulate (fun n => finrank K (zeroSpace A (n+1)))
    (fun _ => Submodule.finrank_mono (zeroSpace_mono A (Nat.le_succ _)))
    (p:=p) (m:=m) (e:=1) (t:=t) (J:=p/2-1) le_rfl (by omega) (by omega)
    (fun n d k hd w sq pay gr => h.forward_rank_step le_rfl tri w sq pay gr
      (zeroSpace_mono A (Nat.le_succ _)) (mat_zeroSpace ho _ (by omega)) (diag_zeroSpace A _)
      (fun _ hi => probe_zeroSpace ho (by omega))
      (fun l hl => zeroSpace_mono A (by omega) (monomialStageDefect_mem A l)))
  rw [show p/2-1+1 = p/2 by omega] at front
  have rear := backward_charge h (e:=1) le_rfl tri hp m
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
