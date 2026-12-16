module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedStableTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedMixedTransfer
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Excluding mixed fully supported intervals by their actual samples -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial Matrix Reverse

set_option maxHeartbeats 2000000

/-- If both actual ingresses are fully paid and at least one
of their physical intervals is full, the width/dead-space guards
give a contradiction to the actual divided-power sample bank.
The one-shift case uses its predecessor through the earlier
supported interval. No rational transfer is assumed. -/
theorem ResidualBand.anchored_supported_mixed_no_bank
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g≤d+2) (liveWidth : g<c-p) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → g≤rowIngress T₀ 0 p c →
    (b=a+2*g ∨ c=p+2*g) → False := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ wide
  let L := (Module.finBasis K ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c)).equivFun
  obtain ⟨r,U,M,rp,inj,unit,_,pen,transfer⟩ :=
    P.anchored_supported_invertible_matrix_transfer anchor origin units top tri large
      a₀ ab bp pc last width liveWidth flat₁ flat₂ paid₁ paid₂
  let _ : Nonempty (Fin r) := ⟨⟨0,rp⟩⟩
  exact P.anchored_supported_mixed_no_matrix_transfer tri origin top a₀ ab bp pc last
    L U M inj unit flat₁ flat₂ paid₁ paid₂ wide pen transfer


/-- At the actual central cuts of the two-slack bank, both full
ingresses and one full physical interval are incompatible for
g at least three. The width and live-direction guards are paid
by the weak envelope, not assumed of either interval. -/
theorem ResidualBand.anchored_mixed_central_no_one_full
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C⊓annih P.W)
    let a := e (g-1)+1
    let b := e g
    let p := b+1
    let c := e (g+1)
    g≤rowIngress T 0 a b → g≤rowIngress T 0 p c →
    (b=a+2*g ∨ c=p+2*g) → False := by
  intro T C e a b p c paid₁ paid₂ full
  let h := P.anchored_rows (e := 0) tri origin top
  have gsub : g-1+1=g := by omega
  have a₀ : 0<a := Nat.succ_pos _
  have earlier := (h.weak_two_slack (by omega : g-1<2*g) near).1
  have later := (h.weak_two_slack (by omega : g<2*g) near).1
  have f₁ := h.weak_block earlier
  rw [gsub] at earlier f₁
  have ab : a≤b := earlier
  have bp : b≤p := Nat.le_succ _
  have pc : p≤c := later
  have last : c≤d+1 := rowEnd_le _
  have ac := ab.trans (bp.trans pc)
  have f₂ := h.weak_block later
  have flat₁ : rowLevel T (C⊓annih P.W) 0 a=rowLevel T (C⊓annih P.W) 0 b :=
    f₁.1.trans f₁.2.1.symm
  have flat₂ : rowLevel T (C⊓annih P.W) 0 p=rowLevel T (C⊓annih P.W) 0 c :=
    f₂.1.trans f₂.2.1.symm
  have payB := (P.weak_plateau_detection tri origin top a₀ ab
    ((bp.trans pc).trans last) flat₁ paid₁ ab ((bp.trans pc).trans last)).2.1
  have payC := (P.weak_plateau_detection tri origin top a₀ ab
    ((bp.trans pc).trans last) flat₁ paid₁ ac last).2.1
  change rowKappa T C 0 b+g+1=b at payB
  change rowKappa T C 0 c+g+1=c at payC
  have capB := (h.weak_envelope (by omega : g≤2*g+1)).1
  obtain ⟨capC,loC⟩ := h.weak_envelope (by omega : g+1≤2*g+1)
  change rowKappa T C 0 b≤weakBudget g g at capB
  change rowKappa T C 0 c≤weakBudget g (g+1) at capC
  change d+1+weakBudget g (g+1) ≤ rowKappa T C 0 c+(2*g*(g+2)+1)+(g+1) at loC
  have budgetB : weakBudget g g=g*g+2*g := by simp only [weakBudget,le_rfl,ite_true]; ring
  have sum : 2*g*(g+2)+1=g*g+4*g+1+g*g := by ring
  have budgetC : weakBudget g (g+1)=g*g+4*g+1 := by
    simp only [weakBudget,show ¬ g+1≤g by omega,ite_false]
    rw [show 2*g+1-(g+1)=g by omega,sum,Nat.add_sub_cancel]
  rw [budgetB] at capB
  rw [budgetC] at capC loC
  have total₁ : (2*g*(g+2)+1)+(g+1)=2*g*g+5*g+2 := by ring
  rw [Nat.add_assoc _ (2*g*(g+2)+1) (g+1),total₁] at loC
  have width : c-1+g*g≤d+2 := by
    have rel : 2*g*g=g*g+g*g := by ring
    rw [rel] at near
    omega
  have liveWidth : g<c-p := by
    change g<c-(b+1)
    omega
  exact P.anchored_supported_mixed_no_bank anchor origin units top tri large a₀ ab bp pc last
    width liveWidth flat₁ flat₂ paid₁ paid₂ full

end RKResearch.Certified.Graded.Chronological
