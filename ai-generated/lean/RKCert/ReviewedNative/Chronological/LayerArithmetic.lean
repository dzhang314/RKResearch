module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Arithmetic of the additional chronological rank layers

A degree window unlocks a layer on an interval of grades. The total can
be counted by grades or by layers. No tableau or matrix result enters.
-/
namespace RKResearch.Certified.Graded.Chronological

open scoped BigOperators

/-- Degree of the divided-power window for layer k. -/
def layerDegree (k : ℕ) : ℕ := 4*k*k-1

/-- Layers above the baseline two that are paid at grade j. -/
def activeLayers (p j : ℕ) : Finset ℕ :=
  (Finset.Icc 3 p).filter fun k =>
    layerDegree k ≤ j+1 ∧ 2*layerDegree k ≤ p ∧ j+layerDegree k ≤ p

/-- Extra dimensions accumulated before the cut J. -/
def layerExtra (p J : ℕ) : ℕ := ∑ j ∈ Finset.Ico 5 J, (activeLayers p j).card

/-- The same total, counting each paid layer over all its grades. -/
def totalLayerExtra (p : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 3 p).filter (fun k => 8*k*k ≤ p+2), (p+4-8*k*k)

theorem mem_activeLayers {p j k : ℕ} :
    k ∈ activeLayers p j ↔
      3 ≤ k ∧ k ≤ p ∧ layerDegree k ≤ j+1 ∧ 2*layerDegree k ≤ p ∧ j+layerDegree k ≤ p := by
  simp [activeLayers, and_assoc]

theorem layerDegree_ge {k : ℕ} (hk : 3 ≤ k) : 35 ≤ layerDegree k := by
  have h : 4*3*3 ≤ 4*k*k := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hk) hk
  unfold layerDegree
  omega

private theorem layer_twice_product (k : ℕ) : 8*k*k = 2*(4*k*k) := by
  simp only [← Nat.mul_assoc]

theorem layer_paid_iff {k p : ℕ} (hk : 3 ≤ k) :
    2*layerDegree k ≤ p ↔ 8*k*k ≤ p+2 := by
  have hd := layerDegree_ge hk
  rw [layer_twice_product]
  unfold layerDegree at *
  omega

/-- The finite sum needs no separate cap on the index of a paid layer. -/
theorem layer_index_le_order {k p : ℕ} (hk : 3 ≤ k) (pay : 8*k*k ≤ p+2) : k ≤ p := by
  have h : 3*k ≤ k*k := Nat.mul_le_mul_right k hk
  have h' : 8*(3*k) ≤ 8*(k*k) := Nat.mul_le_mul_left 8 h
  simp only [← Nat.mul_assoc] at h'
  omega

/-- A pointwise increment bound for the active layers bounds their count.
The premise is arithmetic and can be supplied by any rank argument. -/
theorem activeLayers_subset {p j g : ℕ} (le : ∀ k ∈ activeLayers p j, k ≤ g) :
    activeLayers p j ⊆ Finset.Icc 3 g := by
  intro k hk
  exact Finset.mem_Icc.mpr ⟨(mem_activeLayers.mp hk).1, le k hk⟩

theorem card_activeLayers_le {p j g : ℕ} (le : ∀ k ∈ activeLayers p j, k ≤ g) :
    (activeLayers p j).card ≤ g-2 := by
  have h := Finset.card_le_card (activeLayers_subset le)
  rw [Nat.card_Icc] at h
  omega

theorem two_add_card_activeLayers_le {p j g : ℕ} (g2 : 2 ≤ g)
    (le : ∀ k ∈ activeLayers p j, k ≤ g) :
    2+(activeLayers p j).card ≤ g := by
  have h := card_activeLayers_le le
  omega

theorem layerExtra_succ {p J : ℕ} (hJ : 5 ≤ J) :
    layerExtra p (J+1) = layerExtra p J + (activeLayers p J).card := by
  unfold layerExtra
  exact Finset.sum_Ico_succ_top hJ _

/-- A single accumulation theorem for any natural-valued grade sequence. -/
theorem layerExtra_accumulate {p J : ℕ} (f : ℕ → ℕ) (hJ : 5 ≤ J)
    (base : 5 ≤ f 5)
    (two : ∀ j, 5 ≤ j → j < J → f j+2 ≤ f (j+1))
    (paid : ∀ j, 5 ≤ j → j < J → ∀ k ∈ activeLayers p j, f j+k ≤ f (j+1)) :
    5+2*(J-5)+layerExtra p J ≤ f J := by
  have aux (n : ℕ) (hn : 5+n ≤ J) : 5+2*n+layerExtra p (5+n) ≤ f (5+n) := by
    induction n with
    | zero => simpa [layerExtra] using base
    | succ n ih =>
      have prev := ih (by omega)
      have inc := two (5+n) (by omega) (by omega)
      have size := two_add_card_activeLayers_le
        (p:=p) (j:=5+n) (g:=f (5+n+1)-f (5+n)) (by omega) (by
          intro k hk
          have e := paid (5+n) (by omega) (by omega) k hk
          omega)
      rw [show 5+(n+1)=5+n+1 by omega, layerExtra_succ (by omega)]
      omega
  have h := aux (J-5) (by omega)
  rwa [show 5+(J-5)=J by omega] at h

private theorem active_grades_eq {p J k : ℕ} (hk : k ∈ Finset.Icc 3 p)
    (hJ : p-7 ≤ J) (pay : 2*layerDegree k ≤ p) :
    ((Finset.Ico 5 J).filter fun j => k ∈ activeLayers p j) =
      Finset.Icc (layerDegree k-1) (p-layerDegree k) := by
  have h := layerDegree_ge (Finset.mem_Icc.mp hk).1
  ext j
  rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, mem_activeLayers]
  have hk' := Finset.mem_Icc.mp hk
  omega

private theorem card_active_grades {p J k : ℕ} (hk : k ∈ Finset.Icc 3 p)
    (hJ : p-7 ≤ J) :
    ((Finset.Ico 5 J).filter (fun j => k ∈ activeLayers p j)).card =
      if 8*k*k ≤ p+2 then p+4-8*k*k else 0 := by
  have hk3 := (Finset.mem_Icc.mp hk).1
  by_cases pay : 2*layerDegree k ≤ p
  · have hd := layerDegree_ge hk3
    rw [active_grades_eq hk hJ pay, Nat.card_Icc, ite_eq_left ((layer_paid_iff hk3).mp pay),
      layer_twice_product]
    unfold layerDegree at *
    omega
  · have empty : ((Finset.Ico 5 J).filter fun j => k ∈ activeLayers p j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact pay (mem_activeLayers.mp (Finset.mem_filter.mp hj).2).2.2.2.1
    rw [empty, Finset.card_empty, ite_eq_right (fun h => pay ((layer_paid_iff hk3).mpr h))]

/-- Every cut at or after p−7 contains the entire contribution of each
paid layer. This includes both ordinary chronological cuts. -/
theorem layerExtra_eq_totalLayerExtra {p J : ℕ} (hJ : p-7 ≤ J) :
    layerExtra p J = totalLayerExtra p := by
  calc
    layerExtra p J = ∑ j ∈ Finset.Ico 5 J, ∑ k ∈ Finset.Icc 3 p,
        if k ∈ activeLayers p j then 1 else 0 := by
      unfold layerExtra
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_boole]
      congr 1
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_Icc.mpr ⟨(mem_activeLayers.mp h).1,
        (mem_activeLayers.mp h).2.1⟩, h⟩, fun h => h.2⟩
    _ = ∑ k ∈ Finset.Icc 3 p, ∑ j ∈ Finset.Ico 5 J,
        if k ∈ activeLayers p j then 1 else 0 := Finset.sum_comm
    _ = totalLayerExtra p := by
      unfold totalLayerExtra
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      simpa only [Finset.sum_boole, Nat.cast_id] using card_active_grades hk hJ

theorem layerExtra_at_sub_five (p : ℕ) :
    layerExtra p (p-5) = totalLayerExtra p := layerExtra_eq_totalLayerExtra (by omega)

theorem layerExtra_at_sub_seven (p : ℕ) :
    layerExtra p (p-7) = totalLayerExtra p := layerExtra_eq_totalLayerExtra (by omega)

end RKResearch.Certified.Graded.Chronological
