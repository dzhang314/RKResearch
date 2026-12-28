module
public import RKCert.ReviewedNative.Chronological.GlobalGrades
import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- Rank of a physical prefix in the common mesh, at a grade
within the global mark interval. The extension outside is unused. -/
def meshPrefix (D V : ℕ→Submodule K (Fin n→K)) {q : ℕ} (L : Fin q→ℕ) (j x : ℕ) : ℕ :=
  if hj : j<q then prefixActive (activePositions (D j) (V j)) x*L ⟨j,hj⟩ else 0

theorem meshPrefix_eq (D V : ℕ→Submodule K (Fin n→K)) {q : ℕ}
    (L : Fin q→ℕ) (j x : ℕ) (hj : j<q) :
    meshPrefix D V L j x=prefixActive (activePositions (D j) (V j)) x*L ⟨j,hj⟩ := by
  simp [meshPrefix,hj]

/-- There is one weight per block and one (potentially smaller)
weight per actual active rank. -/
def ScheduledGroup.blockWeight {D V : ℕ→Submodule K (Fin n→K)} {g h s q : ℕ}
    (Q : ScheduledGroup F D V g h s) (L : Fin q→ℕ) (R : ℕ) (η S : F) (k : Fin Q.blocks) : F :=
  meshWeight (markMeshRank D V 0 q L) R (meshPrefix D V L g (Q.cuts.cut k.val)) η S

def rankWeight (D V : ℕ→Submodule K (Fin n→K)) {q : ℕ}
    (L : Fin q→ℕ) (R : ℕ) (η S : F) (j : ℕ) (i : Fin n) : F :=
  meshWeight (markMeshRank D V 0 q L) (R+R) (meshPrefix D V L j (i.val+1)) η S

def markTentWeight (D V : ℕ→Submodule K (Fin n→K)) {q : ℕ}
    (L : Fin q→ℕ) (η S : F) (i : MarkAtom D V 0 q) : F :=
  let r := markMeshRank D V 0 q L
  let k := (markEnum D V 0 q).symm i
  η+((min (strictRankBelow r k) (strictRankAbove r k):ℕ):F)/S

theorem markTentWeight_nonneg {D V : ℕ→Submodule K (Fin n→K)} {q : ℕ}
    (L : Fin q→ℕ) (η S : F) (hη : 0≤η) (hS : 0≤S) (i : MarkAtom D V 0 q) :
    0≤markTentWeight D V L η S i := by
  unfold markTentWeight
  exact add_nonneg hη (div_nonneg (Nat.cast_nonneg _) hS)

theorem markTentWeight_total {D V : ℕ→Submodule K (Fin n→K)} {q : ℕ}
    (L : Fin q→ℕ) (η S : F) (hS : 0<S) :
    (∑ i,markTentWeight D V L η S i)≤
      (Fintype.card (MarkAtom D V 0 q):F)*η+(Fintype.card (MarkAtom D V 0 q):F)^2/(4*S) := by
  let r := markMeshRank D V 0 q L
  have he := Fintype.sum_equiv (markEnum D V 0 q).symm
    (markTentWeight D V L η S) (fun k=>η+((min (strictRankBelow r k) (strictRankAbove r k):ℕ):F)/S)
    (fun i=>rfl)
  rw [he]
  exact weighted_mark_tent_bound r _ η S hS (fun _=>le_rfl)

theorem ScheduledGroup.blockWeight_lower {D V : ℕ→Submodule K (Fin n→K)} {g h s q : ℕ}
    (Q : ScheduledGroup F D V g h s) (L : Fin q→ℕ) (R : ℕ) (η S : F)
    (hS : 0≤S) (k : Fin Q.blocks) : η≤Q.blockWeight L R η S k :=
  meshWeight_lower _ _ _ _ _ hS

theorem ScheduledGroup.blockWeight_upper {D V : ℕ→Submodule K (Fin n→K)} {g h s q : ℕ}
    (Q : ScheduledGroup F D V g h s) (L : Fin q→ℕ) (R : ℕ) (η S : F)
    (hS : 0<S) (k : Fin Q.blocks) :
    Q.blockWeight L R η S k≤η+(Fintype.card (MarkAtom D V 0 q):F)/S :=
  meshWeight_upper _ _ _ _ _ hS

theorem rankWeight_pos (D V : ℕ→Submodule K (Fin n→K)) {q : ℕ}
    (L : Fin q→ℕ) (R : ℕ) (η S : F) (hη : 0<η) (hS : 0≤S) (j : ℕ) (i : Fin n) :
    0<rankWeight D V L R η S j i :=
  hη.trans_le (meshWeight_lower _ _ _ _ _ hS)

/-- Every point in a kept block is close to the initial prefix rank
of that block, with the same integer mesh at every grade. -/
theorem paidWord_group_mesh_prefix_close {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (g h s : ℕ) (Q : ScheduledGroup F (paidWordDefect A b p) (acWordSpace A) g h s)
    (hh : 2≤h) (hs : s=Nat.sqrt (visiblePop p g)) (hbig : 32*scaleGroup h*h*h*h≤s)
    (hmark : 16*h*h*windowMarks (paidWordDefect A b p) (acWordSpace A) g (g+scaleGroup h)≤visiblePop p g)
    (q : ℕ) (hq : q<p) (hfit : g+scaleGroup h≤q)
    (L : Fin q→ℕ) (N R : ℕ) (hN : N=h*h*R) (hR : 0<R) (hL : ∀ j,visiblePop p j.val*L j=N)
    (k : Fin Q.blocks) (j x : ℕ) (hj : g≤j) (hj' : j<g+scaleGroup h)
    (hx : Q.cuts.cut k.val≤x) (hx' : x≤Q.cuts.cut (k.val+1)) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    meshPrefix D V L g (Q.cuts.cut k.val)≤meshPrefix D V L j x+R ∧
      meshPrefix D V L j x≤meshPrefix D V L g (Q.cuts.cut k.val)+R := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  have hgq : g<q := by omega
  have hjq : j<q := by omega
  have hbudget := kept_group_rank_budgets p g h s hs hh hbig
  change meshPrefix D V L g (Q.cuts.cut k.val)≤meshPrefix D V L j x+R ∧ meshPrefix D V L j x≤meshPrefix D V L g (Q.cuts.cut k.val)+R
  rw [meshPrefix_eq D V L g _ hgq,meshPrefix_eq D V L j _ hjq]
  exact paidWord_group_mesh_close hord g j (g+scaleGroup h) (Q.cuts.cut k.val) (Q.cuts.cut (k.val+1)) x h (h*s)
    N R (L ⟨g,hgq⟩) (L ⟨j,hjq⟩) (by omega) hj (by omega) (by omega) hx hx'
    (Q.active_bound k) hbudget.1 hmark (by simpa only [Nat.add_sub_cancel_left] using hbudget.2)
    hN hR (hL ⟨g,hgq⟩) (hL ⟨j,hjq⟩)

/-- A block's weight dominates the U weight at every point in it. -/
theorem paidWord_group_rankWeight_le {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (g h s : ℕ) (Q : ScheduledGroup F (paidWordDefect A b p) (acWordSpace A) g h s)
    (hh : 2≤h) (hs : s=Nat.sqrt (visiblePop p g)) (hbig : 32*scaleGroup h*h*h*h≤s)
    (hmark : 16*h*h*windowMarks (paidWordDefect A b p) (acWordSpace A) g (g+scaleGroup h)≤visiblePop p g)
    (q : ℕ) (hq : q<p) (hfit : g+scaleGroup h≤q)
    (L : Fin q→ℕ) (N R : ℕ) (hN : N=h*h*R) (hR : 0<R) (hL : ∀ j,visiblePop p j.val*L j=N)
    (η S : F) (hS : 0<S) (k : Fin Q.blocks) (j : ℕ) (i : Fin n)
    (hj : g≤j) (hj' : j<g+scaleGroup h)
    (hx : Q.cuts.cut k.val≤ i.val) (hx' : i.val<Q.cuts.cut (k.val+1)) :
    rankWeight (paidWordDefect A b p) (acWordSpace A) L R η S j i≤Q.blockWeight L R η S k := by
  have hc := paidWord_group_mesh_prefix_close hord g h s Q hh hs hbig hmark q hq hfit L N R hN hR hL k j (i.val+1) hj hj' (by omega) (by omega)
  exact meshWeight_wider_le _ _ _ _ _ _ hS hc.1 hc.2

/-- The same block's weight is bounded by the global tent weight of
every birth mark in that block, without discarding coincident marks. -/
theorem paidWord_group_markWeight_le {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (g h s : ℕ) (Q : ScheduledGroup F (paidWordDefect A b p) (acWordSpace A) g h s)
    (hh : 2≤h) (hs : s=Nat.sqrt (visiblePop p g)) (hbig : 32*scaleGroup h*h*h*h≤s)
    (hmark : 16*h*h*windowMarks (paidWordDefect A b p) (acWordSpace A) g (g+scaleGroup h)≤visiblePop p g)
    (q : ℕ) (hq : q<p) (hfit : g+scaleGroup h≤q)
    (L : Fin q→ℕ) (N R : ℕ) (hN : N=h*h*R) (hR : 0<R) (hL : ∀ j,visiblePop p j.val*L j=N)
    (η S : F) (hS : 0<S)
    (i : MarkAtom (paidWordDefect A b p) (acWordSpace A) g (scaleGroup h)) :
    Q.blockWeight L R η S (Q.cuts.cell (markAtomSite i))≤
      markTentWeight (paidWordDefect A b p) (acWordSpace A) L η S (globalMark _ _ hfit i) := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let k := Q.cuts.cell (markAtomSite i)
  have hx := (Q.cuts.cell_interval_iff k (markAtomSite i)).mp rfl
  have hj : g+i.1.val<g+scaleGroup h := by have := i.1.isLt; omega
  have hc := paidWord_group_mesh_prefix_close hord g h s Q hh hs hbig hmark q hq hfit L N R hN hR hL k
    (g+i.1.val) ((markAtomSite i).val+1) (by omega) hj (by omega) (by omega)
  have hr : markMeshRank D V 0 q L ((markEnum D V 0 q).symm (globalMark D V hfit i))=
      meshPrefix D V L (g+i.1.val) ((markAtomSite i).val+1) := by
    rw [globalMark_mesh,meshPrefix_eq D V L _ _ (by omega)]
  unfold ScheduledGroup.blockWeight markTentWeight
  refine meshWeight_tent _ _ _ _ _ hS _ ?_ ?_
  · rw [hr]
    exact hc.1
  · rw [hr]
    exact hc.2

end
end RKResearch.Certified.Graded.Chronological
