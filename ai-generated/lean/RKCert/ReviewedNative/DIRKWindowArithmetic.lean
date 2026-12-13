module

public import RKCert.ReviewedNative.Chronological.LayerArithmetic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace RKResearch.Certified.Graded.Chronological

open scoped BigOperators

/-- The full paid adjacent layers, including layers one and two.
For d = 4k²−1, the inclusive grade interval has p+1−2d terms. -/
def dirkWindowWeight (p : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 p).filter (fun k => 2*layerDegree k+1 ≤ p),
    (p+1-2*layerDegree k)

theorem dirkWindowWeight_twenty_nine : dirkWindowWeight 29 = 24 := by decide

private def weakWindowLayers (p j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 p).filter fun k =>
    layerDegree k ≤ j+1 ∧ 2*layerDegree k+1 ≤ p ∧ j+layerDegree k+1 ≤ p

private def weakWindowCut (p J : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 2 J, (weakWindowLayers p j).card

/-- The same finite interchange used by the strict layer count, with
neither the range of grades nor the first available layer built in. -/
private theorem sum_card_filter_swap (S T : Finset ℕ) (Q : ℕ → ℕ → Prop)
    [DecidableRel Q] :
    (∑ j ∈ S, (T.filter (Q j)).card) =
      ∑ k ∈ T, (S.filter (fun j => Q j k)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem weakWindowCut_swap (p J : ℕ) :
    weakWindowCut p J =
      ∑ k ∈ Finset.Icc 1 p, ((Finset.Ico 2 J).filter
        (fun j => k ∈ weakWindowLayers p j)).card := by
  have inside (j : ℕ) :
      (Finset.Icc 1 p).filter (fun k => k ∈ weakWindowLayers p j) = weakWindowLayers p j := by
    ext k
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
  simpa only [inside, weakWindowCut] using
    sum_card_filter_swap (Finset.Ico 2 J) (Finset.Icc 1 p) (fun j k => k ∈ weakWindowLayers p j)

private theorem weakLayer_cut_count {p k : ℕ} (hp : 30 ≤ p) (hk : k ∈ Finset.Icc 1 p) :
    ((Finset.Ico 2 (p-15)).filter (fun j => k ∈ weakWindowLayers p j)).card +
      (if k = 1 then 12 else 0) =
      if 2*layerDegree k+1 ≤ p then p+1-2*layerDegree k else 0 := by
  have deg1 : layerDegree 1 = 3 := by decide
  by_cases one : k = 1
  · subst k
    have rows : (Finset.Ico 2 (p-15)).filter (fun j => 1 ∈ weakWindowLayers p j) =
        Finset.Ico 2 (p-15) := by
      ext j
      rw [Finset.mem_filter]
      refine ⟨And.left, fun hj => ⟨hj, ?_⟩⟩
      have interval := Finset.mem_Ico.mp hj
      exact Finset.mem_filter.mpr ⟨hk, by rw [deg1]; omega⟩
    rw [rows, Nat.card_Ico, deg1, ite_eq_left (rfl : (1 : ℕ) = 1),
      ite_eq_left (show 2*3+1 ≤ p by omega)]
    omega
  · have two : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have deg15 : 15 ≤ layerDegree k := by
      have low : 4*2*2 ≤ 4*k*k := Nat.mul_le_mul (Nat.mul_le_mul_left 4 two) two
      exact Nat.sub_le_sub_right low 1
    by_cases paid : 2*layerDegree k+1 ≤ p
    · have rows : (Finset.Ico 2 (p-15)).filter (fun j => k ∈ weakWindowLayers p j) =
          Finset.Icc (layerDegree k-1) (p-1-layerDegree k) := by
        ext j
        rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, weakWindowLayers, Finset.mem_filter]
        simp only [hk, true_and, paid]
        omega
      rw [rows, Nat.card_Icc, ite_eq_right one, ite_eq_left paid]
      omega
    · have rows : (Finset.Ico 2 (p-15)).filter (fun j => k ∈ weakWindowLayers p j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact paid ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2.2.1)
      simp [rows, one, paid]

private theorem dirkWindowWeight_eq_cut_add_twelve {p : ℕ} (hp : 30 ≤ p) :
    dirkWindowWeight p = weakWindowCut p (p-15) + 12 := by
  have one : 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have extra : (∑ k ∈ Finset.Icc 1 p, if k = 1 then (12 : ℕ) else 0) = 12 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ h; simp [h]
    · intro h; exact (h one).elim
  rw [dirkWindowWeight, Finset.sum_filter, weakWindowCut_swap]
  calc
    _ = ∑ k ∈ Finset.Icc 1 p, (((Finset.Ico 2 (p-15)).filter
        (fun j => k ∈ weakWindowLayers p j)).card + if k = 1 then 12 else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (weakLayer_cut_count hp hk).symm
    _ = _ := by rw [Finset.sum_add_distrib, extra]

theorem weakWindowWeight_le_rank_cut {p : ℕ} (hp : 30 ≤ p) (f : ℕ → ℕ)
    (mono : Monotone f)
    (paid : ∀ j k, 1 ≤ k → layerDegree k ≤ j+1 → 2*layerDegree k+1 ≤ p →
      j+layerDegree k+1 ≤ p → f j + k ≤ f (j+1)) :
    f 2 + dirkWindowWeight p ≤ f (p-15) + 12 := by
  let J := p-15
  have step (j : ℕ) (_ : j ∈ Finset.Ico 2 J) :
      f j + (weakWindowLayers p j).card ≤ f (j+1) := by
    let g := f (j+1)-f j
    have inside : weakWindowLayers p j ⊆ Finset.Icc 1 g := by
      intro k hk
      obtain ⟨slots, grade, moment, defect⟩ := Finset.mem_filter.mp hk
      have positive := (Finset.mem_Icc.mp slots).1
      have inc := paid j k positive grade moment defect
      refine Finset.mem_Icc.mpr ⟨positive, ?_⟩
      dsimp only [g]
      omega
    have count := Finset.card_le_card inside
    rw [Nat.card_Icc] at count
    have monoJ : f j ≤ f (j+1) := mono (Nat.le_succ j)
    dsimp only [g] at count
    omega
  have total := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib,
    Finset.sum_eq_sum_Ico_succ_bot (show 2 < J by dsimp [J]; omega) f,
    Finset.sum_Ico_add' f 2 J 1,
    Finset.sum_Ico_succ_top (show 3 ≤ J by dsimp [J]; omega) f] at total
  simp only [show (2 : ℕ) + 1 = 3 by decide] at total
  have w := dirkWindowWeight_eq_cut_add_twelve hp
  change dirkWindowWeight p = weakWindowCut p J + 12 at w
  unfold weakWindowCut at w
  change f 2 + dirkWindowWeight p ≤ f J + 12
  omega

end RKResearch.Certified.Graded.Chronological
