module

public import RKCert.ReviewedNative.Chronological.AnchoredPlateau
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ClearExcept
import Lean.Elab.Tactic.Omega

public section

/-! # Locating saturated plateaus for lower triangular primitives

The cut after level i is the last prefix of level at most i. This
choice charges a skipped level zero and gives the same endpoints
whether or not the next level is present. -/

namespace RKResearch.Certified.Graded.Chronological

open Module

/-- Maximum cumulative κ after weak level i. -/
@[expose] def weakBudget (g i : ℕ) : ℕ :=
  if i ≤ g then i*(i+2) else 2*g*(g+2)+1 - (2*g+1-i)*(2*g+1-i)

private theorem weakBudget_tail {g i : ℕ} (hi : g ≤ i) :
    weakBudget g i + (2*g+1-i)*(2*g+1-i) = 2*g*(g+2)+1 := by
  have total : g*(g+2)+(g+1)*(g+1) = 2*g*(g+2)+1 := by ring
  by_cases h : i ≤ g
  · simp only [weakBudget, h, ite_true]
    rw [show i = g by omega, show 2*g+1-g = g+1 by omega]
    exact total
  · simp only [weakBudget, h, ite_false]
    have u : 2*g+1-i ≤ g+1 := by omega
    have := Nat.mul_le_mul u u
    omega

private theorem weakBudget_step {g i : ℕ} (hi : i ≤ 2*g) :
    weakBudget g (i+1) = weakBudget g i + 1 + 2*min (i+1) (2*g-i) := by
  by_cases h : i < g
  · simp only [weakBudget, show i+1 ≤ g from h, h.le, ite_true,
      min_eq_left (by omega : i+1 ≤ 2*g-i)]
    ring
  · have endCost := weakBudget_tail (le_of_not_gt h)
    have next := weakBudget_tail (by omega : g ≤ i+1)
    rw [show 2*g+1-i = 2*g-i+1 by omega,
      show (2*g-i+1)*(2*g-i+1) = (2*g-i)*(2*g-i)+1+2*(2*g-i) by ring] at endCost
    rw [show 2*g+1-(i+1) = 2*g-i by omega] at next
    omega

variable {K : Type*} [Field K] {n g : ℕ}
  {x : Fin n → K} {T B : (Fin n → K) →ₗ[K] (Fin n → K)}
  {R C Y : Submodule K (Fin n → K)}

local notation "E" => Fin n → K

/-- Last weak cut of level at most i, with cut zero always available. -/
@[expose] noncomputable def rowEnd (T : E →ₗ[K] E) (Y : Submodule K E) (i : ℕ) : ℕ :=
  Nat.findGreatest (fun a => rowLevel T Y 0 a ≤ i) n

theorem rowEnd_le (i : ℕ) : rowEnd T Y i ≤ n := Nat.findGreatest_le n

theorem rowEnd_level (i : ℕ) : rowLevel T Y 0 (rowEnd T Y i) ≤ i :=
  Nat.findGreatest_spec (P := fun a => rowLevel T Y 0 a ≤ i) (Nat.zero_le n)
    (by rw [rowLevel_zero]; exact Nat.zero_le _)

theorem rowEnd_mono : Monotone (rowEnd T Y) := fun _ _ le =>
  Nat.findGreatest_mono (fun _ h => h.trans le) le_rfl

/-- All three entry edges and plateau charges are tight when their
combined allowance is exhausted. The first-deficient allocation
has ingress caps p,p,p+1. -/
private theorem three_tight {p g z t r a b a' c a'' d u v w : ℕ}
    (base : r+2*g ≤ z) (last : z+4*g ≤ d+1)
    (before : p+1 = g) (square : t+2*g = z+1)
    (left : a ≤ r+1) (lc : b ≤ a+2*u) (lu : u ≤ p)
    (mid : a' ≤ b+1) (mc : c ≤ a'+2*v) (mv : v < g)
    (right : a'' ≤ c+1) (rc : d ≤ a''+2*w) (rw : w ≤ g) :
    a = t ∧ b = z-1 ∧ u = p ∧ a' = z ∧ c = z+2*g-2 ∧ v = p ∧
    a'' = z+2*g-1 ∧ d = z+4*g-1 ∧ w = g := by
  omega

private theorem edgeCosts {g : ℕ} (large : 2 ≤ g) :
    weakBudget g (g-2)+2*g = g*g ∧ weakBudget g (g+1) = g*g+4*g+1 ∧
    (g-1)*(g-1)+2*g = g*g+1 := by
  have sub₁ : g-1+1 = g := by omega
  have sub₂ : g-2+2 = g := by omega
  have early : weakBudget g (g-2)+2*g = g*g := by
    simp only [weakBudget, Nat.sub_le, ite_true, sub₂]
    rw [← Nat.add_mul, sub₂]
  have late := weakBudget_step (by omega : g ≤ 2*g)
  rw [show min (g+1) (2*g-g) = g by omega] at late
  have middle : weakBudget g g = g*g+2*g := by simp [weakBudget]; ring
  refine ⟨early, by omega, ?_⟩
  conv => lhs; rhs; rw [← sub₁]
  conv => rhs; lhs; rw [← sub₁]
  ring

private theorem three_paid_at_three_slack {g z r a b m s p c u v w : ℕ}
    (large : 2≤g) (base : r+2*g≤z) (last : z+4*g≤c+2)
    (left : a≤r+1) (lc : b≤a+2*u) (lu : u≤g-1)
    (mid : m≤b+1) (mc : s≤m+2*v) (mv : v<g)
    (right : p≤s+1) (rc : c≤p+2*w) (rw : w≤g) :
    u=g-1 ∧ v=g-1 ∧ w=g ∧ (c+1=z+4*g ∨ c+2=z+4*g) ∧
      (a+2*(g-1)-b)+(p+2*g-c)+c+1≤z+4*g := by
  omega

namespace AnchoredRows

variable (h : AnchoredRows g 0 x T B R C Y)
include h

/-- Any attained level has a single entry edge followed by a split. -/
theorem weak_block {i : ℕ} (present : rowEnd T Y i < rowEnd T Y (i+1)) :
    let b := rowEnd T Y i
    let a := b+1
    let c := rowEnd T Y (i+1)
    let u := rowIngress T 0 a c
    let κ := rowKappa T C 0
    let f := rowLevel T Y 0
    f a = i+1 ∧ f c = i+1 ∧ κ a ≤ κ b+1 ∧ κ c ≤ κ a+2*u ∧
      u ≤ min (i+1) (2*g-i) ∧
      u + (finrank K (rowGraph T 0 c) - κ c) ≤ i+1 ∧
      (u = i+1 → rowGraph T 0 c ≤ C) := by
  let b := rowEnd T Y i
  let a := b+1
  let c := rowEnd T Y (i+1)
  have endCut : c ≤ n := rowEnd_le _
  have ac : a ≤ c := present
  have above : ¬ rowLevel T Y 0 a ≤ i := Nat.findGreatest_is_greatest
    (P := fun a => rowLevel T Y 0 a ≤ i) (show rowEnd T Y i < a from Nat.lt_succ_self _) (ac.trans endCut)
  have le : rowLevel T Y 0 a ≤ rowLevel T Y 0 c := rowLevel_mono ac
  have hi : rowLevel T Y 0 c ≤ i+1 := rowEnd_level _
  have level : rowLevel T Y 0 a = i+1 := by omega
  have last : rowLevel T Y 0 c = i+1 := by omega
  have step := (h.kappa_growth (show b ≤ a from Nat.le_succ _) (ac.trans endCut)).2
  obtain ⟨_,gain,split,late,early,read,full⟩ :=
    h.plateau (show 0 < a from Nat.succ_pos b) ac endCut (level.trans last.symm)
  simp only [Nat.zero_min, Nat.sub_zero, Nat.add_zero] at split late early
  rw [level] at late early read full
  refine ⟨level,last,?_,?_,?_,read,full⟩
  all_goals dsimp only [a,b,c] at *; omega

/-- Deficit is monotone: a missed charge cannot be recovered later. -/
theorem weak_budget {i j : ℕ} (ij : i ≤ j) (hj : j ≤ 2*g+1) :
    let q := fun t => rowKappa T C 0 (rowEnd T Y t)
    q j + weakBudget g i ≤ q i + weakBudget g j := by
  let q := fun t => rowKappa T C 0 (rowEnd T Y t)
  change q j + weakBudget g i ≤ q i + weakBudget g j
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have prior := ih (by omega)
    have step := weakBudget_step (by omega : j ≤ 2*g)
    have gain : q (j+1) ≤ q j + 1 + 2*min (j+1) (2*g-j) := by
      rcases (rowEnd_mono (T := T) (Y := Y) (Nat.le_succ j)).eq_or_lt with same | present
      · have eq : q (j+1) = q j := congrArg (rowKappa T C 0) same.symm
        omega
      · obtain ⟨_,_,entry,split,bound,_,_⟩ := h.weak_block present
        unfold q
        omega
    omega

/-- Both sides of every partial sum, with no assumption that any
particular level occurs. -/
theorem weak_envelope {i : ℕ} (hi : i ≤ 2*g+1) :
    let q := rowKappa T C 0 (rowEnd T Y i)
    q ≤ weakBudget g i ∧ n + weakBudget g i ≤ q + (2*g*(g+2)+1) + (g+1) := by
  have left := h.weak_budget (Nat.zero_le i) hi
  have right := h.weak_budget hi le_rfl
  have st := h.kappa_zero (Nat.eq_zero_of_le_zero (rowEnd_level 0))
  have terminal : rowEnd T Y (2*g+1) = n := Nat.findGreatest_eq (h.level_cap (a := n) le_rfl)
  have total := weakBudget_tail (by omega : g ≤ 2*g+1)
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at total
  dsimp only at left right ⊢
  rw [st, show weakBudget g 0 = 0 by simp [weakBudget]] at left
  rw [terminal,total] at right
  have paid : n ≤ rowKappa T C 0 n + (g+1) := h.paid _ le_rfl
  omega

/-- At most two missing charges force every level from 1 through
2g, with at most one unit missing in its ingress. -/
theorem weak_two_slack {i : ℕ} (hi : i < 2*g) (near : 2*g*g + 5*g ≤ n) :
    let b := rowEnd T Y i
    let c := rowEnd T Y (i+1)
    let u := rowIngress T 0 (b+1) c
    b < c ∧ min (i+1) (2*g-i) ≤ u+1 := by
  obtain ⟨bound,_⟩ := h.weak_envelope (by omega : i ≤ 2*g+1)
  obtain ⟨_,paid⟩ := h.weak_envelope (by omega : i+1 ≤ 2*g+1)
  rw [weakBudget_step (by omega : i ≤ 2*g)] at paid
  have total : 2*g*(g+2)+1+(g+1) = 2*g*g+5*g+2 := by ring
  have present : rowEnd T Y i < rowEnd T Y (i+1) := by
    apply lt_of_le_of_ne (rowEnd_mono (Nat.le_succ _))
    intro eq
    rw [← eq] at paid
    omega
  obtain ⟨_,_,entry,split,_,_,_⟩ := h.weak_block present
  exact ⟨present, by omega⟩

/-- A first-deficient ingress and a fully paid terminal rank fix
the preceding and central cuts. Only slack through that terminal
cut is used here; no lower bound on the total bank width is needed. -/
theorem first_deficient_cuts_of_terminal_rank (large : 2 ≤ g)
    (endRank : g*g+4*g ≤ rowKappa T C 0 (rowEnd T Y (g+1))+1)
    (short : rowIngress T 0 (rowEnd T Y (g-1)+1) (rowEnd T Y g) < g) :
    let a := rowEnd T Y (g-2)+1
    let b := rowEnd T Y (g-1)
    let c := rowEnd T Y g
    let d := rowEnd T Y (g+1)
    let κ := rowKappa T C 0
    let u := rowIngress T 0
    a≤b ∧ c+1≤d ∧ rowLevel T Y 0 a=g-1 ∧ rowLevel T Y 0 (c+1)=rowLevel T Y 0 d ∧
    κ a = (g-1)*(g-1) ∧ κ b = g*g-1 ∧ u a b = g-1 ∧ rowGraph T 0 b ≤ C ∧
    κ (b+1) = g*g ∧ κ c = g*g+2*g-2 ∧ u (b+1) c = g-1 ∧
    κ (c+1) = g*g+2*g-1 ∧ κ d = g*g+4*g-1 ∧ u (c+1) d = g ∧
    finrank K (rowGraph T 0 d) ≤ κ d+1 := by
  have sub₁ : g-1+1 = g := by omega
  have sub₂ : g-2+1 = g-1 := by omega
  obtain ⟨early,late,square⟩ := edgeCosts large
  have base := (h.weak_envelope (by omega : g-2 ≤ 2*g+1)).1
  have prefixPaid {i : ℕ} (hi : i≤g+1) :
      weakBudget g i ≤ rowKappa T C 0 (rowEnd T Y i)+2 := by
    have pay := h.weak_budget hi (by omega : g+1≤2*g+1)
    dsimp only at pay
    rw [late] at pay
    omega
  have present {i : ℕ} (hi : i≤g) : rowEnd T Y i < rowEnd T Y (i+1) := by
    obtain same|lt := (rowEnd_mono (T := T) (Y := Y) (Nat.le_succ i)).eq_or_lt
    · have hi' : i+1≤g+1 := Nat.succ_le_succ hi
      have lo := prefixPaid hi'
      have up := (h.weak_envelope (by omega : i≤2*g+1)).1
      have step := weakBudget_step (by omega : i≤2*g)
      rw [← same,step] at lo
      have cost : 1≤min (i+1) (2*g-i) := by omega
      omega
    · exact lt
  have left := h.weak_block (present (Nat.sub_le g 2))
  have middle := h.weak_block (present (Nat.sub_le g 1))
  have right := h.weak_block (present (le_refl g))
  rw [sub₂] at left
  rw [sub₁] at middle
  obtain ⟨level₀,_,entry₀,split₀,bound₀,_,full₀⟩ := left
  obtain ⟨_,_,entry₁,split₁,_,_,_⟩ := middle
  obtain ⟨fst₂,lst₂,entry₂,split₂,bound₂,read₂,_⟩ := right
  rw [min_eq_left (by omega : g-1≤2*g-(g-2))] at bound₀
  rw [show min (g+1) (2*g-g)=g by omega] at bound₂
  obtain ⟨a,b,u,m,c,v,s,d,w⟩ := three_tight
    ((Nat.add_le_add_right base _).trans_eq early) endRank sub₁ square
    entry₀ split₀ bound₀ entry₁ split₁ short entry₂ split₂ bound₂
  have ab := present (Nat.sub_le g 2)
  rw [sub₂] at ab
  rw [w] at read₂
  refine ⟨ab,present le_rfl,level₀,fst₂.trans lst₂.symm,a,b,u,full₀ u,m,c,v,s,d,w,?_⟩
  clear * - read₂
  omega

/-- A deficit in the first central ingress spends both missing charges.
This identifies the preceding, first central and second central intervals
without assuming either error detection or a physical block placement. -/
theorem first_deficient (large : 2 ≤ g) (near : 2*g*g+5*g ≤ n)
    (short : rowIngress T 0 (rowEnd T Y (g-1)+1) (rowEnd T Y g) < g) :
    let a := rowEnd T Y (g-2)+1
    let b := rowEnd T Y (g-1)
    let c := rowEnd T Y g
    let d := rowEnd T Y (g+1)
    let κ := rowKappa T C 0
    let u := rowIngress T 0
    n = 2*g*g+5*g ∧
    κ a = (g-1)*(g-1) ∧ κ b = g*g-1 ∧ u a b = g-1 ∧ rowGraph T 0 b ≤ C ∧
    κ (b+1) = g*g ∧ κ c = g*g+2*g-2 ∧ u (b+1) c = g-1 ∧
    κ (c+1) = g*g+2*g-1 ∧ κ d = g*g+4*g-1 ∧ u (c+1) d = g ∧
    finrank K (rowGraph T 0 d) ≤ κ d+1 := by
  obtain ⟨_,late,_⟩ := edgeCosts large
  have last := (h.weak_envelope (by omega : g+1 ≤ 2*g+1)).2
  have total : 2*g*(g+2)+1+(g+1) = 2*g*g+5*g+2 := by ring
  rw [late, Nat.add_assoc _ (2*g*(g+2)+1), total] at last
  have paid : g*g+4*g ≤ rowKappa T C 0 (rowEnd T Y (g+1))+1 := by omega
  have cuts := h.first_deficient_cuts_of_terminal_rank large paid short
  have atEnd := cuts.2.2.2.2.2.2.2.2.2.2.2.2.1
  change rowKappa T C 0 (rowEnd T Y (g+1))=g*g+4*g-1 at atEnd
  have width : n=2*g*g+5*g := by omega
  exact ⟨width,cuts.2.2.2.2⟩

/-- A skipped level whose ingress budget is at least two already
costs more than three weak-ledger debits. -/
theorem weak_three_slack_present {i : ℕ} (hi : i < 2*g)
    (ingress : 2≤min (i+1) (2*g-i)) (near : 2*g*g+5*g≤n+1) :
    let b := rowEnd T Y i
    let c := rowEnd T Y (i+1)
    let u := rowIngress T 0 (b+1) c
    b<c ∧ min (i+1) (2*g-i)≤u+1 := by
  obtain ⟨bound,_⟩ := h.weak_envelope (by omega : i≤2*g+1)
  obtain ⟨_,paid⟩ := h.weak_envelope (by omega : i+1≤2*g+1)
  rw [weakBudget_step (by omega : i≤2*g)] at paid
  have total : 2*g*(g+2)+1+(g+1)=2*g*g+5*g+2 := by ring
  have present : rowEnd T Y i<rowEnd T Y (i+1) := by
    apply lt_of_le_of_ne (rowEnd_mono (Nat.le_succ _))
    intro eq
    rw [← eq] at paid
    omega
  obtain ⟨_,_,entry,split,_,_,_⟩ := h.weak_block present
  exact ⟨present,by omega⟩

/-- With three debits, the first short ingress spends two. The
preceding and terminal ingresses are full, and their combined lost
outgoing charge is at most the single residual debit. -/
theorem first_deficient_cuts_of_three_slack (large : 3≤g) (near : 2*g*g+5*g≤n+1)
    (short : rowIngress T 0 (rowEnd T Y (g-1)+1) (rowEnd T Y g)<g) :
    let a := rowEnd T Y (g-2)+1
    let b := rowEnd T Y (g-1)
    let s := rowEnd T Y g
    let p := s+1
    let c := rowEnd T Y (g+1)
    let κ := rowKappa T C 0
    let u := rowIngress T 0
    a≤b ∧ b+1≤s ∧ p≤c ∧
    rowLevel T Y 0 a=g-1 ∧ rowLevel T Y 0 a=rowLevel T Y 0 b ∧
    rowLevel T Y 0 p=rowLevel T Y 0 c ∧
    u a b=g-1 ∧ u (b+1) s=g-1 ∧ u p c=g ∧ rowGraph T 0 b≤C ∧
    (κ c+1=g*g+4*g ∨ κ c+2=g*g+4*g) ∧
    κ b≤κ a+2*(g-1) ∧ κ c≤κ p+2*g ∧
    (κ a+2*(g-1)-κ b)+(κ p+2*g-κ c)+κ c+1≤g*g+4*g := by
  intro a b s p c κ u
  let e := rowEnd T Y
  have s₁ : g-1+1=g := by omega
  have s₂ : g-2+1=g-1 := by omega
  obtain ⟨early,late,_⟩ := edgeCosts (by omega : 2≤g)
  have base := (h.weak_envelope (by omega : g-2≤2*g+1)).1
  have paid := (h.weak_envelope (by omega : g+1≤2*g+1)).2
  rw [late,Nat.add_assoc _ (2*g*(g+2)+1),
    show 2*g*(g+2)+1+(g+1)=2*g*g+5*g+2 by ring] at paid
  change n+(g*g+4*g+1)≤κ c+(2*g*g+5*g+2) at paid
  have last : g*g+4*g≤κ c+2 := by omega
  have present {i : ℕ} (lo : g - 2 ≤ i) (hi : i ≤ g) : e i < e (i+1) :=
    (h.weak_three_slack_present (i := i) (by omega) (by omega) near).1
  have aB : e (g-2) < e (g-2+1) := present le_rfl (Nat.sub_le _ _)
  have bS : e (g-1) < e (g-1+1) := present (by omega) (Nat.sub_le _ _)
  have pC : e g < e (g+1) := present (Nat.sub_le _ _) le_rfl
  have left := h.weak_block aB
  have middle := h.weak_block bS
  have right := h.weak_block pC
  rw [s₂] at aB left
  rw [s₁] at bS middle
  obtain ⟨la,lb,le₀,lc,lu,_,cover⟩ := left
  obtain ⟨_,_,me,mc,_,_,_⟩ := middle
  obtain ⟨lp,lC,re,rc,ru,_,_⟩ := right
  rw [min_eq_left (by omega : g-1≤2*g-(g-2))] at lu
  rw [show min (g+1) (2*g-g)=g by omega] at ru
  obtain ⟨u₀,v₀,w₀,endCharge,combined⟩ := three_paid_at_three_slack (by omega)
    ((Nat.add_le_add_right base _).trans_eq early) last le₀ lc lu me mc short re rc ru
  exact ⟨aB,bS,pC,la,la.trans lb.symm,lp.trans lC.symm,u₀,v₀,w₀,cover u₀,endCharge,
    u₀ ▸ lc,w₀ ▸ rc,combined⟩

end AnchoredRows

end RKResearch.Certified.Graded.Chronological
