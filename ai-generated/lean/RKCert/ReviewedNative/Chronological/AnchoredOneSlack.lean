module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedMixedExit
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # One missing central charge cannot survive -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

private theorem central_weak_costs {g : ℕ} (g₀ : 0<g) :
    weakBudget g (g-1)+1=g*g ∧ weakBudget g (g+1)=g*g+4*g+1 := by
  have sg : g-1+1=g := Nat.sub_add_cancel g₀
  refine ⟨?_,?_⟩
  · simp only [weakBudget,Nat.sub_le,ite_true]
    calc
      _ = (g-1+1)*(g-1+1) := by ring
      _ = _ := by rw [sg]
  · simp only [weakBudget,show ¬g+1≤g by omega,ite_false]
    rw [show 2*g+1-(g+1)=g by omega,
      show 2*g*(g+2)+1=g*g+4*g+1+g*g by ring,Nat.add_sub_cancel]

/-- At most one missing charge forces both central ingresses to
be fully paid and at least one literal interval to be full. The
mixed exclusion therefore needs no extra two-short or deficient
scalar branch at this width. -/
theorem ResidualBand.one_slack_impossible {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (large : 3≤g)
    (near : 2*g*g+5*g+1≤d+1) : False := by
  let T := P.bandTransport.vecMulLinear
  let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
  let Y := C ⊓ annih P.W
  let e := rowEnd T Y
  let r := e (g-1)
  let a := r+1
  let b := e g
  let p := b+1
  let c := e (g+1)
  let κ := rowKappa T C 0
  let u := rowIngress T 0 a b
  let v := rowIngress T 0 p c
  let h := P.anchored_rows (e := 0) tri origin top
  have mild : 2*g*g+5*g≤d+1 := by omega
  have gs : g-1+1=g := by omega
  have present₁ := (h.weak_two_slack (by omega : g-1<2*g) mild).1
  have seg₁ := h.weak_block present₁
  rw [gs] at present₁ seg₁
  have present₂ := (h.weak_two_slack (by omega : g<2*g) mild).1
  have seg₂ := h.weak_block present₂
  have ab : a≤b := present₁
  have bp : b≤p := Nat.le_succ _
  have pc : p≤c := present₂
  have last : c≤d+1 := rowEnd_le _
  have ac := ab.trans (bp.trans pc)
  have a₀ : 0<a := Nat.succ_pos _
  obtain ⟨levA,levB,ent₁,span₁,lim₁,_⟩ := seg₁
  obtain ⟨levP,levC,ent₂,span₂,lim₂,_⟩ := seg₂
  change κ a≤κ r+1 at ent₁
  change κ b≤κ a+2*u at span₁
  change κ p≤κ b+1 at ent₂
  change κ c≤κ p+2*v at span₂
  have ub : u≤g := by
    change u≤min g (2*g-(g-1)) at lim₁
    exact lim₁.trans (min_le_left _ _)
  have vb : v≤g := by
    change v≤min (g+1) (2*g-g) at lim₂
    exact (lim₂.trans (min_le_right _ _)).trans_eq (by omega)
  obtain ⟨cost₀,cost₁⟩ := central_weak_costs (by omega : 0<g)
  have budget₀ := (h.weak_envelope (by omega : g-1≤2*g+1)).1
  change κ r≤weakBudget g (g-1) at budget₀
  have budget₁ := (h.weak_envelope (by omega : g+1≤2*g+1)).2
  change d+1+weakBudget g (g+1) ≤ κ c+(2*g*(g+2)+1)+(g+1) at budget₁
  rw [cost₁,Nat.add_assoc _ (2*g*(g+2)+1) (g+1),
    show 2*g*(g+2)+1+(g+1)=2*g*g+5*g+2 by ring] at budget₁
  have lo : g*g+4*g≤κ c := by omega
  have paid : g≤u ∧ g≤v := by omega
  have flat₁ : rowLevel T Y 0 a=rowLevel T Y 0 b := levA.trans levB.symm
  have flat₂ : rowLevel T Y 0 p=rowLevel T Y 0 c := levP.trans levC.symm
  have cut {i : ℕ} (ai : a ≤ i) (ic : i ≤ c) : κ i+g+1=i :=
    (P.weak_plateau_detection tri origin top a₀ ab ((bp.trans pc).trans last)
      flat₁ paid.1 ai (ic.trans last)).2.1
  have rankA := cut le_rfl ac
  have rankB := cut ab (bp.trans pc)
  have rankP := cut (ab.trans bp) pc
  have rankC := cut ac le_rfl
  have full : b=a+2*g ∨ c=p+2*g := by
    by_contra! none
    omega
  exact P.anchored_mixed_central_no_one_full anchor origin units top tri large mild
    paid.1 paid.2 full

/-- The strengthened weak-bank threshold for k at least four.
Lower budgets are padded with no change to the actual band. -/
theorem ResidualBand.rank_of_one_slack_width {K : Type*} [Field K] {d g k : ℕ}
    (P : ResidualBand K d g) (large : 4≤k)
    (width : 2*k*k+k-2≤d+1) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ j : ℕ, 0<j → j≤d → (j:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0) : k≤g := by
  by_contra! small
  let r := k-1
  let Q : ResidualBand K d r :=
    ⟨P.h,P.x,P.B,P.W,P.rank.trans (by dsimp [r]; omega),P.independent,
      P.clockDefect,P.primDefect⟩
  have rk : r+1=k := Nat.sub_add_cancel (by omega)
  have sz : 2*k*k+k=2*r*r+5*r+3 := by rw [← rk]; ring
  exact Q.one_slack_impossible anchor origin units top tri
    (by dsimp [r]; omega) (by omega)

end RKResearch.Certified.Graded.Chronological
