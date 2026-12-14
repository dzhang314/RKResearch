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

private theorem accumulate (D : ℕ → ℕ) (mono : ∀ n, D n ≤ D (n+1))
    {e m t J : ℕ} (start : t ≤ 1-e) (le : t ≤ J)
    (pay : ∀ n, n < J → ∀ k, 1 ≤ k → wordRankThreshold e k ≤ n+2 → D n + k ≤ D (n+1)) :
    D t + wordRankCharge e m (J+1) ≤ D J := by
  induction J,le using Nat.le_induction with
  | base =>
    have z : wordRankCharge e m (t+1) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have pos := (Finset.mem_Icc.mp hk).1
      unfold wordRankThreshold
      by_cases he : e = 0
      · have := Nat.mul_le_mul (show 2 ≤ 2*k by omega) (show 1 ≤ k-e by omega)
        split <;> omega
      · split <;> omega
    rw [z, add_zero]
  | succ j h ih =>
    have old := ih (fun n hn => pay n (by omega))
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
      have := pay j (by omega) k pos act
      exact Finset.mem_Icc.mpr ⟨pos, by omega⟩
    have hc := Finset.card_le_card sub
    rw [Nat.card_Icc] at hc
    rw [update]
    have := mono j
    omega

/-- Both parities, arbitrary field, linear word conditions only. The
cutoffs are floor(p/2) and floor((p−1)/2) in the physical tableau. -/
theorem HasACWordOrder.two_sided_stages_field {K : Type*} [Field K] {s p e : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (hp : 4 ≤ p) (m : ℕ) :
    (p+1)/2 + 1 + wordRankCharge e m (p/2) + wordRankCharge e m ((p-1)/2) ≤ s := by
  let D (n : ℕ) := finrank K (acWordZeroSpace A (n+1))
  let B (n : ℕ) := finrank K (primitiveBack A b n)
  have gain (n : ℕ) (hn : n < p/2-1) (k : ℕ) (hk : 1 ≤ k)
      (act : wordRankThreshold e k ≤ n+2) :
      D n + k ≤ D (n+1) ∧ B n + k ≤ B (n+1) := by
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
    exact h.two_sided_rank_step gap tri hd (by unfold d; omega) (by omega) (by omega) grade
  have front := accumulate D (fun _ => Submodule.finrank_mono (acWordZeroSpace_mono A (Nat.le_succ _)))
    (e:=e) (m:=m) (t:=1-e) (J:=p/2-1) le_rfl (by omega)
    (fun n hn k hk act => (gain n hn k hk act).1)
  have rear := accumulate B (fun n => Submodule.finrank_mono (adjointFlag_le_succ (monomialCredit A b) n))
    (e:=e) (m:=m) (t:=p%2-e) (J:=(p-1)/2-1) (by omega) (by omega)
    (fun n hn k hk act => (gain n (by omega) k hk act).2)
  have mid := h.physical_rank_budget (q:=p/2) (n:=(p-1)/2-1) (r:=p%2) gap tri
    (by omega) (by omega) (by omega) (by omega)
  unfold D at front
  unfold B at rear
  rw [show p/2-1+1 = p/2 by omega] at front
  rw [show (p-1)/2-1+1 = (p-1)/2 by omega] at rear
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

end RKResearch.Certified.Graded
