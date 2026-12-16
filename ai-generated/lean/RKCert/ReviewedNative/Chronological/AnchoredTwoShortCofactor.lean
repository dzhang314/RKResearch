module

public import RKCert.ReviewedNative.Chronological.AnchoredTwoShortPolynomialChain
public import RKCert.ReviewedNative.Chronological.AnchoredScalarCofactorExit
import Lean.Elab.Tactic.Omega

public section

/-! # The actual two-short chain pays the shared scalar cofactor charge -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 2100000

/-- The supported two-short primitive profile pays the same shared
cofactor charge as the first-deficient profile. Both endpoint
nullities are the actual supported ones for the same guard, chart
and whole-chain normalized pivot. The conclusion only charges
degree and exceptional starts; no numerator or suffix is assumed. -/
theorem ResidualBand.anchored_two_short_scalar_cofactor_budget
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g≤d+2) (short₁ : b-a=2*g-1) (short₂ : c-p=2*g-1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → g≤rowIngress T₀ 0 p c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    let h := finrank K H
    let t := g-h
    let τ := algebraMap K[X] (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r e : I → K[X]) (m : RatFunc K) (j : I) (v : (Fin (t+1) × I) → RatFunc K),
        let u := τ ∘ r
        let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
          (L.toLinearMap.comp (prefixClock P.x P.W c))
          (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
        let E := (A.map τ).mulVecLin.ker
        let R (i : I) := (r i).comp (X+C (t:K))
        let S (i : I) := (e i).comp (X+C (t:K))
        m≠0 ∧ u∈rationalPencilKernel T D 0 ∧
        m • rationalRead Q (parameterShiftVec I (1:K) u)=rationalRead T u ∧
        (∑ i, e i*r i)=1 ∧ r j≠0 ∧ (∀ i, (r i).natDegree≤(r j).natDegree) ∧
        R j≠0 ∧ v∈E ∧ (∀ w∈E, ∃ z : RatFunc K, w=z • v) ∧
        (∀ i, v (Fin.last t,i)=τ (R i)/τ (R j)) ∧
        (∑ i, S i*R i)=1 ∧
        ∀ bad : Finset K, 0∉bad →
          (∀ z∈bad, 2≤finrank K (A.map (evalRingHom z)).mulVecLin.ker) →
          (r j).natDegree+bad.card+2*g+h*(g-1)≤c+g*g := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ I W L Q D T H h t τ
  obtain ⟨J,onto,guard,r,e,m,j,v,mNZ,pencil,transfer,bezout,pNZ,maximal,
    shiftNZ,mem,line,final,shiftBezout,degreeShift⟩ :=
    P.anchored_two_short_primitive_polynomial_chain anchor origin units top tri large
      a₀ ab bp pc last width short₁ short₂ flat₁ flat₂ paid₁ paid₂
  refine ⟨J,onto,guard,r,e,m,j,v,mNZ,pencil,transfer,bezout,pNZ,maximal,
    shiftNZ,mem,line,final,shiftBezout,?_⟩
  intro bad off high
  let p₀ := a₀.trans_le (ab.trans bp)
  let Q' := L.toLinearMap.comp W.mkQ
  let D' := L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)
  let T' := L.toLinearMap.comp (prefixClock P.x P.W c)
  let R (i : I) := (r i).comp (X+C (t:K))
  let S (i : I) := (e i).comp (X+C (t:K))
  obtain ⟨cardQ,zero,infi⟩ :=
    P.anchored_supported_guarded_endpoint_charges anchor origin units top tri p₀ pc last
      J L flat₂ paid₂ guard
  have cost := shiftedChainPencil_scalar_cofactor_cost (t := t) Q' T' D' J
    (L.surjective.comp W.mkQ_surjective) onto cardQ zero infi bad v R S j off high
    shiftNZ (LinearMap.mem_ker.mp mem) line final shiftBezout
  rw [Fintype.card_fin,degreeShift] at cost
  have hlt : h<g :=
    (P.anchored_supported_terminal_clock_kernel tri origin top anchor units
      p₀ pc last flat₂ paid₂).2 (by omega)
  have t₀ : 0<t := Nat.sub_pos_of_lt hlt
  have ht : t+h=g := Nat.sub_add_cancel hlt.le
  have ac₀ : 0<c := a₀.trans_le (ab.trans (bp.trans pc))
  have cardPrefix : Fintype.card I=c-1 := physical_block_card ac₀ last
  have cards : Fintype.card I+1=c :=
    (congrArg (fun n => n+1) cardPrefix).trans (Nat.sub_add_cancel ac₀)
  exact shiftedChainPencil_scalar_cofactor_rank_budget t₀ ht cards cost

end RKResearch.Certified.Graded.Chronological
