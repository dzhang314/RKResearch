module

public import RKCert.ReviewedNative.Chronological.AnchoredOneSlack
public import RKCert.ReviewedNative.Chronological.AnchoredFirstDeficientScalarExit
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Exact remaining allocations at two central slacks -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

set_option maxHeartbeats 1200000

private theorem two_slack_cut_shape {g a b p c v : ℕ}
    (large : 3 ≤ g) (head : a ≤ g*g+g+1) (tail : g*g+5*g ≤ c)
    (next : p=b+1) (firstWidth : b ≤ a+2*g) (lastWidth : c ≤ p+2*v)
    (cap : v ≤ g) (noMix : v=g → ¬(b=a+2*g ∨ c=p+2*g)) :
    a=g*g+g+1 ∧ c=g*g+5*g ∧
      ((v=g ∧ b+1=a+2*g ∧ c+1=p+2*g) ∨
       (v=g-1 ∧ b=a+2*g ∧ c+2=p+2*g)) := by
  by_cases fullV : v=g
  · have noFull := noMix fullV
    have noFirst : b ≠ a+2*g := fun f => noFull (Or.inl f)
    have noLast : c ≠ p+2*g := fun f => noFull (Or.inr f)
    exact ⟨by omega,by omega,Or.inl ⟨fullV,by omega,by omega⟩⟩
  · have lastShort : v=g-1 := by omega
    exact ⟨by omega,by omega,Or.inr ⟨lastShort,by omega,by omega⟩⟩

/-- The first-deficient scalar exit and the mixed supported exit leave
only the two supported short intervals or the second-deficient interval.
Both alternatives have the same physical initial and terminal cuts.
The argument uses the actual anchored row flag, not a hypothetical ledger. -/
theorem ResidualBand.two_slack_remaining_allocations {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0 < k → k ≤ d → (k:K) ≠ 0)
    (endUnit : ((d+1:ℕ):K) ≠ 0) (top : P.TopPaid)
    (tri : ∀ i j, i.val < j.val → P.B i j=0) (large : 3 ≤ g)
    (near : 2*g*g+5*g ≤ d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    let a := e (g-1)+1
    let b := e g
    let p := b+1
    let c := e (g+1)
    let H := (prefixPrimitive P.primitiveMatrix P.W (g*g+5*g)).ker ⊓
      (prefixClock P.x P.W (g*g+5*g)).ker
    ((∀ k : ℕ, 0 < k → k ≤ 2*(2*g*g+5*g-1) → (k:K) ≠ 0) ∨ 4 ≤ g ∨ 0 < finrank K H) →
    a=g*g+g+1 ∧ c=g*g+5*g ∧ rowIngress T 0 a b=g ∧
      ((rowIngress T 0 p c=g ∧ b+1=a+2*g ∧ c+1=p+2*g) ∨
       (rowIngress T 0 p c=g-1 ∧ b=a+2*g ∧ c+2=p+2*g)) := by
  intro T C Y e a b p c H guard
  let r := e (g-1)
  let κ := rowKappa T C 0
  let u := rowIngress T 0 a b
  let v := rowIngress T 0 p c
  let h := P.anchored_rows (e := 0) tri origin top
  have g₀ : 0 < g := by omega
  have gs : g-1+1=g := Nat.sub_add_cancel g₀
  have present₁ := (h.weak_two_slack (by omega : g-1<2*g) near).1
  have seg₁ := h.weak_block present₁
  rw [gs] at present₁ seg₁
  have present₂ := (h.weak_two_slack (by omega : g<2*g) near).1
  have seg₂ := h.weak_block present₂
  have ab : a ≤ b := present₁
  have bp : b ≤ p := Nat.le_succ _
  have pc : p ≤ c := present₂
  have last : c ≤ d+1 := rowEnd_le _
  have a₀ : 0 < a := Nat.succ_pos _
  obtain ⟨levA,levB,ent₁,span₁,lim₁,_⟩ := seg₁
  obtain ⟨_,_,ent₂,span₂,lim₂,_⟩ := seg₂
  change κ a ≤ κ r+1 at ent₁
  change κ b ≤ κ a+2*u at span₁
  change κ p ≤ κ b+1 at ent₂
  change κ c ≤ κ p+2*v at span₂
  have ub : u ≤ g := by
    change u ≤ min g (2*g-(g-1)) at lim₁
    exact lim₁.trans (min_le_left _ _)
  have vb : v ≤ g := by
    change v ≤ min (g+1) (2*g-g) at lim₂
    exact (lim₂.trans (min_le_right _ _)).trans_eq (by omega)
  have paidU : g ≤ u := P.first_deficient_no_short_ingress_of_collision_guard anchor origin units
    endUnit top tri large near guard
  have eqU : u=g := le_antisymm ub paidU
  have beforeCost : weakBudget g (g-1)+1=g*g := by
    simp only [weakBudget,Nat.sub_le,ite_true]
    calc
      _ = (g-1+1)*(g-1+1) := by ring
      _ = _ := by rw [gs]
  have afterCost : weakBudget g (g+1)=g*g+4*g+1 := by
    simp only [weakBudget,show ¬g+1 ≤ g by omega,ite_false]
    rw [show 2*g+1-(g+1)=g by omega,
      show 2*g*(g+2)+1=g*g+4*g+1+g*g by ring,Nat.add_sub_cancel]
  have budget₀ := (h.weak_envelope (by omega : g-1 ≤ 2*g+1)).1
  change κ r ≤ weakBudget g (g-1) at budget₀
  have budget₁ := (h.weak_envelope (by omega : g+1 ≤ 2*g+1)).2
  change d+1+weakBudget g (g+1) ≤ κ c+(2*g*(g+2)+1)+(g+1) at budget₁
  rw [afterCost,Nat.add_assoc _ (2*g*(g+2)+1) (g+1),
    show 2*g*(g+2)+1+(g+1)=2*g*g+5*g+2 by ring] at budget₁
  have lo : g*g+4*g ≤ κ c+1 := by omega
  have flat₁ : rowLevel T Y 0 a=rowLevel T Y 0 b := levA.trans levB.symm
  have cut {i : ℕ} (ai : a ≤ i) (ic : i ≤ c) : κ i+g+1=i :=
    (P.weak_plateau_detection tri origin top a₀ ab ((bp.trans pc).trans last)
      flat₁ paidU ai (ic.trans last)).2.1
  have rankA := cut le_rfl (ab.trans (bp.trans pc))
  have rankB := cut ab (bp.trans pc)
  have rankP := cut (ab.trans bp) pc
  have rankC := cut (ab.trans (bp.trans pc)) le_rfl
  have head : a ≤ g*g+g+1 := by
    clear * - ent₁ beforeCost budget₀ rankA
    omega
  have tail : g*g+5*g ≤ c := by
    clear * - lo rankC
    omega
  have firstWidth : b ≤ a+2*g := by
    clear * - span₁ rankA rankB eqU
    omega
  have lastWidth : c ≤ p+2*v := by
    clear * - span₂ rankP rankC
    omega
  have noMix (fullV : v=g) : ¬(b=a+2*g ∨ c=p+2*g) := by
    have paidV : g ≤ v := fullV.ge
    exact P.anchored_mixed_central_no_one_full anchor origin units top tri large near paidU paidV
  obtain ⟨ha,hc,remain⟩ := two_slack_cut_shape large head tail rfl firstWidth lastWidth vb noMix
  exact ⟨ha,hc,eqU,remain⟩

end RKResearch.Certified.Graded.Chronological
