module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingErrorDimensions
public import RKCert.ReviewedNative.Chronological.AnchoredDetection
import Lean.Elab.Tactic.Omega

public section

/-! # Physical allocation at the one-shorter first-deficient bank -/

namespace RKResearch.Certified.Graded.Chronological

open Module Reverse

/-- The remaining debit at an earlier terminal cut can shorten
the preceding block, shorten the terminal block, or leave both
full. These are physical supported widths: the extra visible error
across the preceding cut is kept separate from its outgoing debit. -/
theorem ResidualBand.first_deficient_three_slack_paid_geometry
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let S := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd S Y
    let a := e (g-2)+1
    let b := e (g-1)
    let m := e g
    let h := m+1
    let c := e (g+1)
    let κ := rowKappa S C 0
    let u := finrank K (prefixErrors P.W a)
    let v := finrank K (prefixErrors P.W b)
    let l := κ a+2*(g-1)-κ b
    let r := κ h+2*g-κ c
    rowIngress S 0 (b+1) m<g →
    a≤b ∧ b+1≤m ∧ h≤c ∧ c≤d+1 ∧
    rowLevel S Y 0 a=g-1 ∧ rowLevel S Y 0 a=rowLevel S Y 0 b ∧
    rowLevel S Y 0 h=rowLevel S Y 0 c ∧
    rowIngress S 0 a b=g-1 ∧ rowIngress S 0 (b+1) m=g-1 ∧ rowIngress S 0 h c=g ∧
    rowGraph S 0 b≤C ∧ finrank K P.W=g ∧ g-1≤u ∧ u≤v ∧ v≤g ∧
    κ b+l=κ a+2*(g-1) ∧ κ c+r=κ h+2*g ∧
    (b-a)+l=2*(g-1)+(v-u) ∧ (c-h)+r=2*g ∧
    ((c=g*g+5*g ∧ l=0 ∧ r=0) ∨
      (c+1=g*g+5*g ∧ ((l=0 ∧ r=0) ∨ (l=1 ∧ r=0) ∨ (l=0 ∧ r=1)))) := by
  classical
  intro S C Y e a b m h c κ u v l r short
  let F := P.anchored_rows (e := 0) tri origin top
  have near : 2*g*g+5*g≤d+1+1 := by omega
  obtain ⟨ab,bm,hc,la,flatA,flatH,ia,im,ih,into,last,κA,κH,combined⟩ :=
    F.first_deficient_cuts_of_three_slack large near short
  have a₀ : 0<a := Nat.succ_pos _
  have h₀ : 0<h := Nat.succ_pos _
  have cn : c≤d+1 := rowEnd_le _
  have bc : b≤c := ((Nat.le_succ b).trans bm).trans ((Nat.le_succ m).trans hc)
  have bn := bc.trans cn
  have an := ab.trans bn
  have vis {i : ℕ} (hi : h ≤ i) (inside : i ≤ d+1) :=
    P.weak_plateau_detection tri origin top h₀ hc cn flatH ih.ge hi inside
  obtain ⟨rank,kH,_⟩ := vis le_rfl (hc.trans cn)
  have kC := (vis hc cn).2.1
  change κ h+g+1=h at kH
  change κ c+g+1=c at kC
  have ext (w : Fin (d+1) → K) (hw : w∈P.W) (i : Fin (d+1)) (iz : i.val=0) : w i=0 := by
    rw [show i=0 from Fin.ext iz]
    exact origin w hw
  have low := anchored_level_le_visible_errors S C P.W ext ((rowGraph_mono ab).trans into)
  change rowLevel S Y 0 a≤u at low
  rw [la] at low
  have mono : u≤v := prefixErrors_finrank_mono P.W ab
  have cap : v≤g := (Submodule.finrank_map_le _ _).trans P.rank
  have wA := P.anchored_prefix_error_width origin top tri a₀ an
  have wB := P.anchored_prefix_error_width origin top tri (a₀.trans_le ab) bn
  change κ a+u=a-1 at wA
  change κ b+v=b-1 at wB
  change κ b≤κ a+2*(g-1) at κA
  change κ c≤κ h+2*g at κH
  change (l+r)+κ c+1≤g*g+4*g at combined
  change (κ c+1=g*g+4*g ∨ κ c+2=g*g+4*g) at last
  have left : κ b+l=κ a+2*(g-1) := by dsimp only [l]; omega
  have right : κ c+r=κ h+2*g := by dsimp only [r]; omega
  refine ⟨ab,bm,hc,cn,la,flatA,flatH,ia,im,ih,into,rank,low,mono,cap,left,right,?_,?_,?_⟩
  · omega
  · omega
  · rcases last with nominal|earlier <;> omega

end RKResearch.Certified.Graded.Chronological
