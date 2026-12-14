module

public import RKCert.ReviewedNative.FiniteLanePacking
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Pack decreasing paths between shrinking anchors

The only geometric inputs are separated intervals and a bound on total
left drift. Word budget, matrix signs and root spacing are not part of
the count. -/
namespace RKResearch.Certified.FiniteLanePacking

private theorem exists_path {ι : Type*} {R : ℕ → ι → Prop}
    {T : ι → ι → Prop} {d m : ℕ} {i : ι}
    (start : R d i)
    (step : ∀ j < m, ∀ a, R (d+j) a → ∃ b, R (d+j+1) b ∧ T a b) :
    ∃ path : Fin (m+1) → ι, path 0 = i ∧
      (∀ j, R (d+j.val) (path j)) ∧
      (∀ j : Fin m, T (path j.castSucc) (path j.succ)) := by
  classical
  let live : ℕ → ι → Prop := fun j a => R (d+j) a
  let next (j : ℕ) (a : ι) : ι :=
    if h : j < m ∧ live j a then Classical.choose (step j h.1 a h.2) else a
  have next_spec {j : ℕ} {a : ι} (hj : j < m) (ha : live j a) :
      live (j+1) (next j a) ∧ T a (next j a) := by
    have hp : j < m ∧ live j a := ⟨hj,ha⟩
    simp only [next, dite_eq_left hp]
    exact Classical.choose_spec (step j hj a ha)
  let path (j : ℕ) : ι := Nat.rec i next j
  have running : ∀ j ≤ m, live j (path j) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact start
    | succ j ih =>
      intro hj
      exact (next_spec (by omega) (ih (by omega))).1
  refine ⟨fun j => path j.val, rfl, fun j => running j.val (Nat.le_of_lt_succ j.isLt), ?_⟩
  intro j
  exact (next_spec j.isLt (running j.val j.isLt.le)).2

section Geometry

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Translate a positive, decreasing one-step reach into a finite in-lane path.
The test sees the *whole* clean lane and the next target interval inside it. -/
private theorem lane_path (c : ι → K) (R : ℕ → ι → Prop)
    {d m : ℕ} {y l a b η : K}
    (yl : 0 < y) (eta : 0 ≤ η) (l0 : 0 ≤ l) (b1 : b ≤ 1)
    (drop : l + (m : K)*η ≤ a) (pay : ∀ t < m, ∀ x,
      R (d+t) x → 0 < c x →
      Set.Ioo ((1-η)*c x) (c x) ⊆ Set.Ioo (l*y) (b*y) →
      ∃ u, R (d+t+1) u ∧ c u ∈ Set.Ioo ((1-η)*c x) (c x))
    (seed : ∃ u, R d u ∧ c u ∈ Set.Ioo (a*y) (b*y)) :
    ∃ path : Fin (m+1) → ι, Function.Injective (c ∘ path) ∧
      ∀ t, c (path t) ∈ Set.Ioo (l*y) (b*y) := by
  obtain ⟨u, hu, hlo, hhi⟩ := seed
  let R' (k : ℕ) (x : ι) : Prop :=
    R k x ∧ (a-((k-d : ℕ) : K)*η)*y < c x ∧ c x < b*y
  have init : R' d u := by
    exact ⟨hu, by simpa only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero] using hlo, hhi⟩
  have extend : ∀ t < m, ∀ x, R' (d+t) x →
      ∃ z, R' (d+t+1) z ∧ c z < c x := by
    intro t ht x hx
    obtain ⟨hxR,hxlo,hxhi⟩ := hx
    rw [Nat.add_sub_cancel_left] at hxlo
    have later : l ≤ a - ((t+1 : ℕ) : K)*η := by
      have tt : (((t+1 : ℕ) : K)) ≤ (m : K) := Nat.cast_le.mpr (by omega)
      exact (le_sub_iff_add_le).2 ((add_le_add_right (mul_le_mul_of_nonneg_right tt eta) l).trans drop)
    have earlier : a - ((t+1 : ℕ) : K)*η ≤ a - (t:K)*η :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ t)) eta) a
    have xp : 0 < c x :=
      (mul_nonneg (l0.trans (later.trans earlier)) yl.le).trans_lt hxlo
    have xy : c x ≤ y := hxhi.le.trans ((mul_le_mul_of_nonneg_right b1 yl.le).trans_eq (one_mul y))
    have floor : (a - ((t+1 : ℕ) : K)*η)*y < (1-η)*c x := by
      calc
        _ = (a - (t:K)*η)*y - η*y := by rw [Nat.cast_add, Nat.cast_one]; ring
        _ < c x - η*c x := (sub_lt_sub_right hxlo (η*y)).trans_le
          (sub_le_sub_left (mul_le_mul_of_nonneg_left xy eta) (c x))
        _ = _ := by ring
    obtain ⟨z,hz,hzl,hzh⟩ := pay t ht x hxR xp (fun w hw =>
      ⟨((mul_le_mul_of_nonneg_right later yl.le).trans_lt floor).trans hw.1,
        hw.2.trans hxhi⟩)
    refine ⟨z, ⟨hz, ?_, hzh.trans hxhi⟩, hzh⟩
    rw [show d+t+1-d=t+1 by omega]
    exact floor.trans hzl
  obtain ⟨path, _, inv, edges⟩ := exists_path init extend
  have anti : StrictAnti (c ∘ path) :=
    Fin.strictAnti_iff_succ_lt.mpr (fun t => edges t)
  refine ⟨path, anti.injective, ?_⟩
  intro t
  obtain ⟨_, lo, hi⟩ := inv t
  rw [Nat.add_sub_cancel_left] at lo
  have tt : (t.val : K) ≤ (m : K) := Nat.cast_le.mpr (Nat.le_of_lt_succ t.isLt)
  have bottom : l ≤ a - (t.val : K)*η :=
    (le_sub_iff_add_le).2 ((add_le_add_right (mul_le_mul_of_nonneg_right tt eta) l).trans drop)
  exact ⟨(mul_le_mul_of_nonneg_right bottom yl.le).trans_lt lo, hi⟩

variable [Fintype ι]

/-- In a packing, obtaining the first positive stage is the only
nonemptiness obligation. The end of each band is the next anchor, not
a minimum over all live stages. The observer of a clean lane need not
provide masked interval hits on the right or in the seed intervals. -/
theorem clock_count_of_interval_hits
    (c : ι → K) (R : ℕ → ι → Prop) (E : Finset K)
    (D G B m : ℕ) (δ η u v : K)
    (u0 : 0 < u) (v1 : v ≤ 1) (eta : 0 ≤ η) (delta : δ ≤ 1)
    (L H : Fin G → K) (l a b : Fin B → K)
    (groups : ∀ g, δ ≤ L g ∧ H g ≤ 1)
    (groupSep : ∀ g h, g < h → H h ≤ L g)
    (lanes : ∀ s, u ≤ l s ∧ l s+(m:K)*η ≤ a s ∧ b s ≤ v)
    (laneSep : ∀ s t, s < t → b s ≤ l t)
    (initial : ∃ x, R 0 x ∧ 0 < c x)
    (left : ∀ k < D, ∀ x, R k x → 0 < c x →
      ∃ z, R (k+1) z ∧ 0 < c z ∧ c z < δ*c x)
    (center : ∀ k < D, ∀ x, R k x → 0 < c x → ∀ g : Fin G,
      ∃ d ≤ k+1, ∃ y, R d y ∧ 0 < c y ∧
        L g*c x ≤ u*c y ∧ v*c y ≤ H g*c x)
    (hit : ∀ k ≤ D+m, ∀ x, R k x → 0 < c x →
      ∀ {L' H' l' r' : K},
      Avoids E (Set.Ioo L' H') → Set.Ioo l' r' ⊆ Set.Ioo L' H' →
      -- The proof supplies one seed request or one right request:
      ((∃ s : Fin B, l' = a s*c x ∧ r' = b s*c x) ∨
        (l' = (1-η)*c x ∧ r' = c x)) →
      ∃ z, R (k+1) z ∧ c z ∈ Set.Ioo l' r') :
    (D*(G*B) - E.card)*(m+1) ≤ Fintype.card ι := by
  classical
  obtain ⟨x0,h0,hp⟩ := initial
  let R' : ℕ → ι → Prop := fun k x => R k x ∧ 0 < c x
  have left' : ∀ k < D, ∀ x, R' (0+k) x →
      ∃ y, R' (0+k+1) y ∧ c y < δ*c x := by
    intro k hk x hx
    simp only [Nat.zero_add] at hx ⊢
    obtain ⟨y,hy,hy0,hyδ⟩ := left k hk x hx.1 hx.2
    exact ⟨y,⟨hy,hy0⟩,hyδ⟩
  obtain ⟨root, _, root_mem, root_edges⟩ := exists_path (R := R') (d := 0) ⟨h0,hp⟩ left'
  have root_pos (k : Fin (D+1)) : 0 < c (root k) := (root_mem k).2
  have root_ant : StrictAnti (c ∘ root) := Fin.strictAnti_iff_succ_lt.mpr fun k =>
    (root_edges k).trans_le
      ((mul_le_mul_of_nonneg_right delta (root_pos k.castSucc).le).trans_eq (one_mul _))
  let A := Fin D × Fin G
  have ctr (e : A) : ∃ d ≤ e.1.val+1, ∃ y, R d y ∧ 0 < c y ∧
      L e.2*c (root e.1.castSucc) ≤ u*c y ∧ v*c y ≤ H e.2*c (root e.1.castSucc) :=
    center e.1.val e.1.isLt (root e.1.castSucc) (by simpa only [Nat.zero_add, Fin.val_castSucc] using (root_mem e.1.castSucc).1)
      (root_pos e.1.castSucc) e.2
  choose depth pieces using ctr
  have rest (e : A) : ∃ y, R (depth e) y ∧ 0 < c y ∧
      L e.2*c (root e.1.castSucc) ≤ u*c y ∧ v*c y ≤ H e.2*c (root e.1.castSucc) :=
    (pieces e).2
  choose middle mmem mpos mgL mgR using rest
  have dpay (e : A) : depth e ≤ e.1.val+1 := (pieces e).1
  let I : Fin D × (Fin G × Fin B) → Set K :=
    fun e => Set.Ioo (l e.2.2*c (middle (e.1,e.2.1))) (b e.2.2*c (middle (e.1,e.2.1)))
  have within_group {k : Fin D} {g : Fin G} {s : Fin B} {z : K} (hz : z ∈ I (k,g,s)) :
      z ∈ Set.Ioo (L g*c (root k.castSucc)) (H g*c (root k.castSucc)) :=
    ⟨((mgL (k,g)).trans (mul_le_mul_of_nonneg_right (lanes s).1 (mpos (k,g)).le)).trans_lt hz.1,
       hz.2.trans_le ((mul_le_mul_of_nonneg_right (lanes s).2.2 (mpos (k,g)).le).trans (mgR (k,g)))⟩
  have within_depth {k : Fin D} {g : Fin G} {s : Fin B} {z : K} (hz : z ∈ I (k,g,s)) :
      z ∈ Set.Ioo (c (root k.succ)) (c (root k.castSucc)) := by
    have h := within_group hz
    have cp := (root_pos k.castSucc).le
    exact ⟨((root_edges k).trans_le (mul_le_mul_of_nonneg_right (groups g).1 cp)).trans h.1,
      h.2.trans_le ((mul_le_mul_of_nonneg_right (groups g).2 cp).trans_eq (one_mul _))⟩
  have disj : Pairwise fun s t => Disjoint (I s) (I t) := by
    rintro ⟨k,g,s⟩ ⟨k',g',s'⟩ ne
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    rcases lt_trichotomy k k' with h | e | h
    · exact (not_lt_of_ge (root_ant.antitone (show k.succ ≤ k'.castSucc by
        exact Nat.succ_le_of_lt h))) ((within_depth hz).1.trans (within_depth hz').2)
    · subst k'
      rcases lt_trichotomy g g' with h | e | h
      · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (groupSep g g' h) (root_pos k.castSucc).le))
          ((within_group hz).1.trans (within_group hz').2)
      · subst g'
        have sn : s ≠ s' := fun e => ne (by rw [e])
        rcases lt_or_gt_of_ne sn with h | h
        · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (laneSep s s' h) (mpos (k,g)).le))
            (hz'.1.trans hz.2)
        · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (laneSep s' s h) (mpos (k,g)).le))
            (hz.1.trans hz'.2)
      · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (groupSep g' g h) (root_pos k.castSucc).le))
          ((within_group hz').1.trans (within_group hz).2)
    · exact (not_lt_of_ge (root_ant.antitone (show k'.succ ≤ k.castSucc by
        exact Nat.succ_le_of_lt h))) ((within_depth hz').1.trans (within_depth hz).2)
  have each : ∀ e, Avoids E (I e) →
      ∃ path : Fin (m+1) → ι, Function.Injective (c ∘ path) ∧ ∀ t, c (path t) ∈ I e := by
    rintro ⟨k,g,s⟩ clean
    let e : A := (k,g)
    let y := middle e
    let z := c y
    have z0 : 0 < z := mpos e
    have dmax := dpay e
    have lm : 0 ≤ l s := u0.le.trans (lanes s).1
    have bm : b s ≤ 1 := (lanes s).2.2.trans v1
    have margin := (lanes s).2.1
    have la : l s ≤ a s :=
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) eta)).trans margin
    have start := hit (depth e) (by have :=k.isLt; omega) y (mmem e) z0
      (L' := l s*z) (H' := b s*z) (l' := a s*z) (r' := b s*z) clean
      (fun _ h => ⟨(mul_le_mul_of_nonneg_right la z0.le).trans_lt h.1, h.2⟩)
      (Or.inl ⟨s,rfl,rfl⟩)
    apply lane_path c R z0 eta lm bm margin _ start
    intro t ht w hw wp inside
    have bound : depth e+1+t ≤ D+m := by have := k.isLt; omega
    have go := hit (depth e+1+t) bound w hw wp clean inside (Or.inr ⟨rfl,rfl⟩)
    exact go
  simpa only [Fintype.card_prod, Fintype.card_fin] using card_le_of_disjoint_lanes c I disj E (m+1) each

end Geometry
end RKResearch.Certified.FiniteLanePacking
