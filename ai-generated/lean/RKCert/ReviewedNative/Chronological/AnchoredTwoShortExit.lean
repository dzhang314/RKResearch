module

public import RKCert.ReviewedNative.Chronological.AnchoredTwoShortDenominator
public import RKCert.ReviewedNative.Chronological.AnchoredFirstDeficientScalarExit
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The actual two-supported-short scalar bank is impossible -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 3200000

/-- Two actual fully supported short central intervals cannot occur
at the two-slack width. The scalar numerator and denominator produce
the genuine retained edges; the same suffix proof as in the
first-deficient allocation then contradicts independence. -/
theorem ResidualBand.anchored_two_short_no_bank
    {K : Type*} [Field K] [IsAlgClosed K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (terminal : c=g*g+5*g) (short₁ : b-a=2*g-1) (short₂ : c-p=2*g-1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → g≤rowIngress T₀ 0 p c →
    ((∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) →
    False := by
  classical
  intro T₀ C₀ Y H flat₁ flat₂ paid₁ paid₂ policy
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let I := PhysicalPrefix (d+1) c
  let W := prefixErrors P.W c
  let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  let Q' := L.toLinearMap.comp W.mkQ
  let D' := L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)
  let T' := L.toLinearMap.comp (prefixClock P.x P.W c)
  let h := finrank K H
  let t := g-h
  let m := 2*g*g+5*g-1
  let τ := algebraMap K[X] (RatFunc K)
  have width : c-1+g*g≤d+2 := by
    rw [terminal]
    have sum : 2*g*g=g*g+g*g := by ring
    rw [sum] at near
    omega
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last)
    flat₁ paid₁ le_rfl (ac.trans last)).2.2
  have seen (w : Fin (d+1) → K) (hw : w∈P.W)
      (hide : ∀ i : Fin (d+1), i.val<a → w i=0) : w=0 := by
    apply read w hw
    intro v hv
    rw [row_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ia : i.val < a
    · have vanish : P.primitiveMatrix.mulVecLin w i=0 := by
        change ∑ j, P.B i j*w j=0
        exact Finset.sum_eq_zero fun j _ => by
          by_cases ja : j.val < a
          · rw [hide j ja,mul_zero]
          · rw [tri i j (ia.trans_le (Nat.le_of_not_gt ja)),zero_mul]
      rw [vanish,mul_zero]
    · rw [mem_rowPrefix.mp hv.1 i ia,zero_mul]
  have tail := (P.anchored_supported_block_kernel tri origin top p₀ pc last flat₂ paid₂).2.2
  have hidden (z : I → K) (hz : z∈H) (i : I) (hi : i.val.val<a) : z i=0 :=
    congrFun (tail z hz.1) ⟨i.val,i.property.1,hi.trans_le (ab.trans bp)⟩
  obtain ⟨J,onto,split,r,e,rate,j,v,rateNZ,pencil,transfer,bezout,pNZ,maximal,shiftNZ,mem,line,
    final,shiftBezout,degreeShift,q₂,gap,peak,half,paid,μ,μ₀,den,num,scalar⟩ :=
    P.anchored_two_short_polynomial_denominator anchor origin units top tri large
      a₀ ab bp pc last width short₁ short₂ flat₁ flat₂ paid₁ paid₂
  let q := (r j).natDegree
  let A := shiftedChainPencil (t := t) Q' T' D' J
  let R (i : I) := (r i).comp (X+C (t:K))
  let S (i : I) := (e i).comp (X+C (t:K))
  obtain ⟨cardQ,zero,infi⟩ := P.anchored_supported_guarded_endpoint_charges anchor origin units top tri
    p₀ pc last J L flat₂ paid₂ split
  have c₀ : 0<c := a₀.trans_le ac
  have cardPfx : Fintype.card I=c-1 := physical_block_card c₀ last
  have cardI : Fintype.card I+1=c :=
    (congrArg (fun n => n+1) cardPfx).trans (Nat.sub_add_cancel c₀)
  have half' : 2*h≤g := half
  have hlt : h<g := by omega
  have ht : t+h=g := Nat.sub_add_cancel hlt.le
  have t₀ : 0<t := Nat.sub_pos_of_lt hlt
  have charge (bad : Finset K) (off : 0∉bad) (high : ∀ n∈bad, 2≤finrank K (A.map (evalRingHom n)).mulVecLin.ker) :
      q+bad.card+5≤m ∧ q+bad.card+2*g+h*(g-1)≤m+1 := by
    have cost := shiftedChainPencil_scalar_cofactor_cost (t := t) Q' T' D' J
      (L.surjective.comp W.mkQ_surjective) onto cardQ zero infi bad v R S j off high
      shiftNZ (LinearMap.mem_ker.mp mem) line final shiftBezout
    rw [Fintype.card_fin,degreeShift] at cost
    change q+bad.card+(t-1)+(t-1)+h+1≤Fintype.card I+t*g at cost
    have budget := shiftedChainPencil_scalar_cofactor_rank_budget t₀ ht cardI cost
    have ex : c+g*g=m+1 := by
      dsimp only [m]
      rw [terminal,Nat.mul_assoc]
      omega
    rw [ex] at budget
    exact ⟨by omega,budget⟩
  obtain ⟨edgeSet,cap,edges⟩ := P.anchored_retained_scalar_edges_of_profile anchor origin units top tri
    large near ac seen J L split hidden half policy r q μ μ₀ q₂ ⟨e,bezout⟩ pencil scalar charge
  have md : m≤d := by dsimp only [m]; omega
  exact P.retained_scalar_suffix_contradiction anchor origin units top tri a₀ ac last md seen
    r μ edgeSet μ₀ q₂ cap maximal gap edges

end RKResearch.Certified.Graded.Chronological
