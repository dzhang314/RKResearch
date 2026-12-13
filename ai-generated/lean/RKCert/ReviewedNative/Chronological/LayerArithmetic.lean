module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Arithmetic of the additional chronological rank layers

The same finite-grade count works for any function giving the required
degree of each layer. The original and one-gap windows are specializations.
No tableau or matrix result enters.
-/
namespace RKResearch.Certified.Graded.Chronological

open scoped BigOperators

/-- Layers above the baseline two, for a specified window-degree function. -/
def activeLayersFor (D : ℕ → ℕ) (p j : ℕ) : Finset ℕ :=
  (Finset.Icc 3 p).filter fun k =>
    D k ≤ j+1 ∧ 2*D k ≤ p ∧ j+D k ≤ p

/-- Extra dimensions accumulated before the cut J. -/
def layerExtraFor (D : ℕ → ℕ) (p J : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 5 J, (activeLayersFor D p j).card

/-- The same total counted by paid layers instead of grades. -/
def totalLayerExtraFor (D : ℕ → ℕ) (p : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 3 p).filter (fun k => 2*D k ≤ p), (p+2-2*D k)

theorem mem_activeLayersFor {D : ℕ → ℕ} {p j k : ℕ} :
    k ∈ activeLayersFor D p j ↔
      3 ≤ k ∧ k ≤ p ∧ D k ≤ j+1 ∧ 2*D k ≤ p ∧ j+D k ≤ p := by
  simp [activeLayersFor, and_assoc]

/-- A pointwise increment bound for the active layers bounds their count. -/
theorem activeLayersFor_subset {D : ℕ → ℕ} {p j g : ℕ}
    (le : ∀ k ∈ activeLayersFor D p j, k ≤ g) :
    activeLayersFor D p j ⊆ Finset.Icc 3 g := by
  intro k hk
  exact Finset.mem_Icc.mpr ⟨(mem_activeLayersFor.mp hk).1, le k hk⟩

theorem card_activeLayersFor_le {D : ℕ → ℕ} {p j g : ℕ}
    (le : ∀ k ∈ activeLayersFor D p j, k ≤ g) :
    (activeLayersFor D p j).card ≤ g-2 := by
  have h := Finset.card_le_card (activeLayersFor_subset le)
  rw [Nat.card_Icc] at h
  omega

theorem two_add_card_activeLayersFor_le {D : ℕ → ℕ} {p j g : ℕ} (g2 : 2 ≤ g)
    (le : ∀ k ∈ activeLayersFor D p j, k ≤ g) :
    2+(activeLayersFor D p j).card ≤ g := by
  have h := card_activeLayersFor_le le
  omega

theorem layerExtraFor_succ {D : ℕ → ℕ} {p J : ℕ} (hJ : 5 ≤ J) :
    layerExtraFor D p (J+1) = layerExtraFor D p J + (activeLayersFor D p J).card := by
  unfold layerExtraFor
  exact Finset.sum_Ico_succ_top hJ _

/-- Accumulate the baseline increments and all layers paid by each grade. -/
theorem layerExtraFor_accumulate {D : ℕ → ℕ} {p J : ℕ} (f : ℕ → ℕ) (hJ : 5 ≤ J)
    (base : 5 ≤ f 5)
    (two : ∀ j, 5 ≤ j → j < J → f j+2 ≤ f (j+1))
    (paid : ∀ j, 5 ≤ j → j < J → ∀ k ∈ activeLayersFor D p j, f j+k ≤ f (j+1)) :
    5+2*(J-5)+layerExtraFor D p J ≤ f J := by
  have aux (n : ℕ) (hn : 5+n ≤ J) :
      5+2*n+layerExtraFor D p (5+n) ≤ f (5+n) := by
    induction n with
    | zero => simpa [layerExtraFor] using base
    | succ n ih =>
      have prev := ih (by omega)
      have inc := two (5+n) (by omega) (by omega)
      have size := two_add_card_activeLayersFor_le
        (D:=D) (p:=p) (j:=5+n) (g:=f (5+n+1)-f (5+n)) (by omega) (by
          intro k hk
          have e := paid (5+n) (by omega) (by omega) k hk
          omega)
      rw [show 5+(n+1)=5+n+1 by omega, layerExtraFor_succ (by omega)]
      omega
  have h := aux (J-5) (by omega)
  rwa [show 5+(J-5)=J by omega] at h

private theorem active_gradesFor_eq {D : ℕ → ℕ} {p J k : ℕ}
    (large : ∀ k, 3 ≤ k → 8 ≤ D k) (hk : k ∈ Finset.Icc 3 p)
    (hJ : p-7 ≤ J) (pay : 2*D k ≤ p) :
    ((Finset.Ico 5 J).filter fun j => k ∈ activeLayersFor D p j) =
      Finset.Icc (D k-1) (p-D k) := by
  have hk' := Finset.mem_Icc.mp hk
  have hd := large k hk'.1
  ext j
  rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, mem_activeLayersFor]
  omega

private theorem card_active_gradesFor {D : ℕ → ℕ} {p J k : ℕ}
    (large : ∀ k, 3 ≤ k → 8 ≤ D k) (hk : k ∈ Finset.Icc 3 p) (hJ : p-7 ≤ J) :
    ((Finset.Ico 5 J).filter (fun j => k ∈ activeLayersFor D p j)).card =
      if 2*D k ≤ p then p+2-2*D k else 0 := by
  by_cases pay : 2*D k ≤ p
  · have hd := large k (Finset.mem_Icc.mp hk).1
    rw [active_gradesFor_eq large hk hJ pay, Nat.card_Icc, ite_eq_left pay]
    omega
  · have empty : ((Finset.Ico 5 J).filter fun j => k ∈ activeLayersFor D p j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact pay (mem_activeLayersFor.mp (Finset.mem_filter.mp hj).2).2.2.2.1
    rw [empty, Finset.card_empty, ite_eq_right pay]

/-- A cut at or after p−7 pays every available grade of every layer,
provided the relevant degrees are at least eight. -/
theorem layerExtraFor_eq_totalLayerExtraFor {D : ℕ → ℕ} {p J : ℕ}
    (large : ∀ k, 3 ≤ k → 8 ≤ D k) (hJ : p-7 ≤ J) :
    layerExtraFor D p J = totalLayerExtraFor D p := by
  calc
    layerExtraFor D p J = ∑ j ∈ Finset.Ico 5 J, ∑ k ∈ Finset.Icc 3 p,
        if k ∈ activeLayersFor D p j then 1 else 0 := by
      unfold layerExtraFor
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_boole]
      congr 1
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_Icc.mpr ⟨(mem_activeLayersFor.mp h).1,
        (mem_activeLayersFor.mp h).2.1⟩, h⟩, fun h => h.2⟩
    _ = ∑ k ∈ Finset.Icc 3 p, ∑ j ∈ Finset.Ico 5 J,
        if k ∈ activeLayersFor D p j then 1 else 0 := Finset.sum_comm
    _ = totalLayerExtraFor D p := by
      unfold totalLayerExtraFor
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      simpa only [Finset.sum_boole, Nat.cast_id] using card_active_gradesFor large hk hJ

private theorem sum_nat_le_of_pointwise {s : Finset ℕ} {f g : ℕ → ℕ}
    (le : ∀ k ∈ s, f k ≤ g k) : (∑ k ∈ s, f k) ≤ ∑ k ∈ s, g k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact Nat.add_le_add (le k (Finset.mem_insert_self k s))
      (ih (fun i hi => le i (Finset.mem_insert_of_mem hi)))

/-- Requiring larger degrees cannot increase the total number of paid layers. -/
theorem totalLayerExtraFor_antitone {D₁ D₂ : ℕ → ℕ}
    (le : ∀ k, 3 ≤ k → D₁ k ≤ D₂ k) (p : ℕ) :
    totalLayerExtraFor D₂ p ≤ totalLayerExtraFor D₁ p := by
  simp only [totalLayerExtraFor, Finset.sum_filter]
  apply sum_nat_le_of_pointwise
  intro k hk
  have hd := le k (Finset.mem_Icc.mp hk).1
  by_cases pay : 2*D₂ k ≤ p
  · have pay' : 2*D₁ k ≤ p := by omega
    rw [ite_eq_left pay, ite_eq_left pay']
    omega
  · rw [ite_eq_right pay]
    exact Nat.zero_le _

/-! ## The original window, with its public definitions and statements -/

/-- Degree of the divided-power window for layer k. -/
def layerDegree (k : ℕ) : ℕ := 4*k*k-1

/-- Layers above the baseline two that are paid at grade j. -/
def activeLayers (p j : ℕ) : Finset ℕ := activeLayersFor layerDegree p j

/-- Extra dimensions accumulated before the cut J. -/
def layerExtra (p J : ℕ) : ℕ := layerExtraFor layerDegree p J

/-- The same total, counting each paid layer over all its grades. -/
def totalLayerExtra (p : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 3 p).filter (fun k => 8*k*k ≤ p+2), (p+4-8*k*k)

theorem mem_activeLayers {p j k : ℕ} :
    k ∈ activeLayers p j ↔
      3 ≤ k ∧ k ≤ p ∧ layerDegree k ≤ j+1 ∧ 2*layerDegree k ≤ p ∧ j+layerDegree k ≤ p :=
  mem_activeLayersFor (D:=layerDegree)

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

theorem totalLayerExtraFor_layerDegree (p : ℕ) :
    totalLayerExtraFor layerDegree p = totalLayerExtra p := by
  simp only [totalLayerExtraFor, totalLayerExtra, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  have hk3 := (Finset.mem_Icc.mp hk).1
  have hp := layer_paid_iff (p:=p) hk3
  by_cases pay : 2*layerDegree k ≤ p
  · have hd := layerDegree_ge hk3
    rw [ite_eq_left pay, ite_eq_left (hp.mp pay), layer_twice_product]
    let t := 4*k*k
    change 35 ≤ t-1 at hd
    change p+2-2*(t-1) = p+4-2*t
    omega
  · rw [ite_eq_right pay, ite_eq_right (fun h => pay (hp.mpr h))]

/-- A pointwise increment bound for the active layers bounds their count.
The premise is arithmetic and can be supplied by any rank argument. -/
theorem activeLayers_subset {p j g : ℕ} (le : ∀ k ∈ activeLayers p j, k ≤ g) :
    activeLayers p j ⊆ Finset.Icc 3 g :=
  activeLayersFor_subset (D:=layerDegree) le

theorem card_activeLayers_le {p j g : ℕ} (le : ∀ k ∈ activeLayers p j, k ≤ g) :
    (activeLayers p j).card ≤ g-2 :=
  card_activeLayersFor_le (D:=layerDegree) le

theorem two_add_card_activeLayers_le {p j g : ℕ} (g2 : 2 ≤ g)
    (le : ∀ k ∈ activeLayers p j, k ≤ g) :
    2+(activeLayers p j).card ≤ g :=
  two_add_card_activeLayersFor_le (D:=layerDegree) g2 le

theorem layerExtra_succ {p J : ℕ} (hJ : 5 ≤ J) :
    layerExtra p (J+1) = layerExtra p J + (activeLayers p J).card :=
  layerExtraFor_succ (D:=layerDegree) hJ

/-- A single accumulation theorem for any natural-valued grade sequence. -/
theorem layerExtra_accumulate {p J : ℕ} (f : ℕ → ℕ) (hJ : 5 ≤ J)
    (base : 5 ≤ f 5)
    (two : ∀ j, 5 ≤ j → j < J → f j+2 ≤ f (j+1))
    (paid : ∀ j, 5 ≤ j → j < J → ∀ k ∈ activeLayers p j, f j+k ≤ f (j+1)) :
    5+2*(J-5)+layerExtra p J ≤ f J :=
  layerExtraFor_accumulate (D:=layerDegree) f hJ base two paid

/-- Every cut at or after p−7 contains the entire contribution of each
paid layer. This includes both ordinary chronological cuts. -/
theorem layerExtra_eq_totalLayerExtra {p J : ℕ} (hJ : p-7 ≤ J) :
    layerExtra p J = totalLayerExtra p := by
  change layerExtraFor layerDegree p J = totalLayerExtra p
  rw [← totalLayerExtraFor_layerDegree]
  exact layerExtraFor_eq_totalLayerExtraFor
    (fun _ hk => (show 8 ≤ 35 by decide).trans (layerDegree_ge hk)) hJ

theorem layerExtra_at_sub_five (p : ℕ) :
    layerExtra p (p-5) = totalLayerExtra p := layerExtra_eq_totalLayerExtra (by omega)

theorem layerExtra_at_sub_seven (p : ℕ) :
    layerExtra p (p-7) = totalLayerExtra p := layerExtra_eq_totalLayerExtra (by omega)

/-! ## The one-gap window -/

/-- Window degree required when adjacent test blocks skip one coordinate. -/
def gapLayerDegree (k : ℕ) : ℕ := 4*k*k-2*k

theorem gapLayerDegree_ge {k : ℕ} (hk : 3 ≤ k) : 30 ≤ gapLayerDegree k := by
  have hm : 12*k ≤ 4*k*k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 hk)
  exact (show 30 ≤ 12*k-2*k by omega).trans (Nat.sub_le_sub_right hm (2*k))

theorem twice_gapLayerDegree (k : ℕ) :
    2*gapLayerDegree k = 8*k*k-4*k := by
  simp only [gapLayerDegree, Nat.mul_sub_left_distrib, ← Nat.mul_assoc]

theorem gap_layer_paid_iff {k p : ℕ} :
    2*gapLayerDegree k ≤ p ↔ 8*k*k-4*k ≤ p := by
  rw [twice_gapLayerDegree]

/-- The bound k≤p in the finite sum excludes no newly paid index. -/
theorem gap_layer_index_le_order {k p : ℕ} (hk : 3 ≤ k) (pay : 8*k*k-4*k ≤ p) :
    k ≤ p := by
  have hm : 24*k ≤ 8*k*k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 8 hk)
  exact ((show k ≤ 24*k-4*k by omega).trans (Nat.sub_le_sub_right hm (4*k))).trans pay

/-- Number of extra dimensions obtainable with one skipped coordinate. -/
def gapTotalLayerExtra (p : ℕ) : ℕ := totalLayerExtraFor gapLayerDegree p

/-- The parentheses express one subtraction in ℕ, not a truncated interim sum. -/
theorem gapTotalLayerExtra_eq_sum (p : ℕ) :
    gapTotalLayerExtra p =
      ∑ k ∈ (Finset.Icc 3 p).filter (fun k => 8*k*k-4*k ≤ p), (p+2-(8*k*k-4*k)) := by
  simp only [gapTotalLayerExtra, totalLayerExtraFor, twice_gapLayerDegree]

theorem layerExtraFor_gap_eq_total {p J : ℕ} (hJ : p-7 ≤ J) :
    layerExtraFor gapLayerDegree p J = gapTotalLayerExtra p :=
  layerExtraFor_eq_totalLayerExtraFor
    (fun _ hk => (show 8 ≤ 30 by decide).trans (gapLayerDegree_ge hk)) hJ

theorem totalLayerExtra_le_gapTotalLayerExtra (p : ℕ) :
    totalLayerExtra p ≤ gapTotalLayerExtra p := by
  rw [← totalLayerExtraFor_layerDegree]
  exact totalLayerExtraFor_antitone (D₁:=gapLayerDegree) (D₂:=layerDegree)
    (fun k hk => Nat.sub_le_sub_left (show 1 ≤ 2*k by omega) (4*k*k)) p

theorem gapTotalLayerExtra_eq_zero_of_lt_sixty {p : ℕ} (hp : p < 60) :
    gapTotalLayerExtra p = 0 := by
  simp only [gapTotalLayerExtra, totalLayerExtraFor, Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro k hk
  have hd := gapLayerDegree_ge (Finset.mem_Icc.mp hk).1
  have no : ¬ 2*gapLayerDegree k ≤ p := by omega
  rw [ite_eq_right no]

end RKResearch.Certified.Graded.Chronological
