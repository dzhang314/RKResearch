module

public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainBothFull
public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainSupportedMixed
import Lean.Elab.Tactic.Omega

public section

/-! # Literal central allocation widths at the third gain -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

set_option maxHeartbeats 1300000

/-- Once the first actual central interval pays both incoming
directions, the seventeen-input envelope leaves only the exact
two-supported-short and second-deficient shapes, or a supported
allocation containing a full physical interval. -/
private theorem ResidualBand.anchored_third_gain_paid_cut_shape
    {K : Type*} [Field K] (P : ResidualBand K 17 2)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    let a := e 1+1
    let b := e 2
    let p := b+1
    let c := e 3
    2≤rowIngress T 0 a b →
    0<a ∧ a≤b ∧ p≤c ∧ a≤7 ∧ b≤a+4 ∧ c≤16 ∧
    rowLevel T Y 0 a=rowLevel T Y 0 b ∧ rowLevel T Y 0 p=rowLevel T Y 0 c ∧
    ((rowIngress T 0 p c=2 ∧ (b=a+4 ∨ c=p+4) ∧ 2≤c-p ∧ c-p≤4) ∨
     (a=7 ∧ c=14 ∧ rowIngress T 0 p c=2 ∧ b=a+3 ∧ c=p+3) ∨
     (a=7 ∧ c=14 ∧ rowIngress T 0 p c=1 ∧ b=a+4 ∧ c=p+2)) := by
  intro T C Y e a b p c paid
  let f := P.anchored_rows (e := 0) tri origin top
  let v := rowIngress T 0 p c
  have next : p=b+1 := rfl
  have near : 2*2*2+5*2≤17+1 := by decide
  have first := (f.weak_two_slack (by decide : 1<2*2) near).1
  have second := (f.weak_two_slack (by decide : 2<2*2) near).1
  have ab : a≤b := first
  have bp : b≤p := Nat.le_succ _
  have pc : p≤c := second
  have tail : c≤18 := rowEnd_le _
  have a₀ : 0<a := Nat.succ_pos _
  obtain ⟨levA,levB,atEntry₁,grow₁,lim₁,_⟩ := f.weak_block first
  obtain ⟨levP,levC,_,grow₂,lim₂,_⟩ := f.weak_block second
  have flat₁ : rowLevel T Y 0 a=rowLevel T Y 0 b := levA.trans levB.symm
  have flat₂ : rowLevel T Y 0 p=rowLevel T Y 0 c := levP.trans levC.symm
  have u : rowIngress T 0 a b=2 := le_antisymm (by exact lim₁) paid
  have vb : v≤2 := lim₂
  have read {i : ℕ} (ai : a ≤ i) (bound : i≤18) :
      rowKappa T C 0 i+2+1=i :=
    (P.weak_plateau_detection tri origin top a₀ ab ((bp.trans pc).trans tail) flat₁ paid ai bound).2.1
  have ra := read le_rfl ((ab.trans (bp.trans pc)).trans tail)
  have rb := read ab ((bp.trans pc).trans tail)
  have rp := read (ab.trans bp) (pc.trans tail)
  have rc := read (ab.trans (bp.trans pc)) tail
  have headCost := (f.weak_envelope (by decide : 1≤2*2+1)).1
  change rowKappa T C 0 (e 1)≤3 at headCost
  change rowKappa T C 0 a≤rowKappa T C 0 (e 1)+1 at atEntry₁
  have before : a≤7 := by omega
  have tailCost := (f.weak_envelope (by decide : 3≤2*2+1)).2
  change 18+13≤rowKappa T C 0 c+17+3 at tailCost
  have after : 14≤c := by omega
  change rowKappa T C 0 b≤rowKappa T C 0 a+2*rowIngress T 0 a b at grow₁
  change rowKappa T C 0 c≤rowKappa T C 0 p+2*v at grow₂
  rw [u] at grow₁
  have w₁ : b≤a+4 := by omega
  have w₂ : c≤p+2*v := by omega
  refine ⟨a₀,ab,pc,before,w₁,by omega,flat₁,flat₂,?_⟩
  change (v=2 ∧ (b=a+4 ∨ c=p+4) ∧ 2≤c-p ∧ c-p≤4) ∨
    (a=7 ∧ c=14 ∧ v=2 ∧ b=a+3 ∧ c=p+3) ∨
    (a=7 ∧ c=14 ∧ v=1 ∧ b=a+4 ∧ c=p+2)
  by_cases full : v=2
  · by_cases oneFull : b=a+4 ∨ c=p+4
    · exact Or.inl ⟨full,oneFull,by omega,by omega⟩
    · have nr : b≠a+4 := fun h => oneFull (Or.inl h)
      have nl : c≠p+4 := fun h => oneFull (Or.inr h)
      exact Or.inr (Or.inl ⟨by omega,by omega,full,by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega,by omega⟩)

/-- Only the deficient first interval, the two supported short
intervals, and the exact second-deficient interval can survive
the actual seventeen-input bank. The both-full and supported
mixed cases are ruled out by their literal physical samples. -/
theorem ResidualBand.anchored_third_gain_remaining_cases
    {K : Type*} [Field K] (P : ResidualBand K 17 2)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤17 → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C⊓annih P.W)
    let a := e 1+1
    let b := e 2
    let p := b+1
    let c := e 3
    rowIngress T 0 a b<2 ∨
    (a=7 ∧ c=14 ∧ 2≤rowIngress T 0 a b ∧
      ((rowIngress T 0 p c=2 ∧ b=a+3 ∧ c=p+3) ∨
       (rowIngress T 0 p c=1 ∧ b=a+4 ∧ c=p+2))) := by
  intro T C e a b p c
  by_cases paid : 2≤rowIngress T 0 a b
  · obtain ⟨a₀,ab,pc,capA,capB,capC,flat₁,flat₂,r⟩ := P.anchored_third_gain_paid_cut_shape origin top tri paid
    have bp : b≤p := Nat.le_succ _
    have next : p=b+1 := rfl
    rcases r with ⟨v,wide,lo,hi⟩|⟨ha,hc,v,bw,cw⟩|⟨ha,hc,v,bw,cw⟩
    · by_cases full : b=a+4 ∧ c=p+4
      · exact (P.anchored_third_gain_both_full_no_bank anchor origin units top tri
          a₀ ab bp pc capC full.1 full.2 flat₁ flat₂ paid v.ge).elim
      · have last : c≤15 := by
          by_contra! over
          have arith {j k l m : ℕ}
              (j₀ : j ≤ 7) (k₀ : k ≤ j+4) (l₀ : l=k+1)
              (ml : l≤m) (w : m-l≤4) (m₀ : 16≤m) :
              k=j+4 ∧ m=l+4 := by omega
          exact full (arith capA capB next pc hi over)
        exact (P.anchored_third_gain_supported_mixed_no_bank anchor origin units top tri
          a₀ ab bp pc last lo flat₁ flat₂ paid v.ge wide).elim
    · exact Or.inr ⟨ha,hc,paid,Or.inl ⟨v,bw,cw⟩⟩
    · exact Or.inr ⟨ha,hc,paid,Or.inr ⟨v,bw,cw⟩⟩
  · exact Or.inl (Nat.lt_of_not_ge paid)

end RKResearch.Certified.Graded.Chronological
