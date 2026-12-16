module

public import RKCert.ReviewedNative.Chronological.AnchoredTwoShortNumerator
public import RKCert.ReviewedNative.Chronological.RationalScalarClockDenominator
import Lean.Elab.Tactic.Omega

public section

/-! # The actual supported two-short denominator is X plus the polynomial degree -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 2700000

/-- The actual two-short primitive profile has scalar rate
`μ X / (X+q)` for its attained polynomial degree q. The two
leading coefficients are paid by the same visible physical head.
The prior exact guarded endpoint and dead-space charge are kept. -/
theorem ResidualBand.anchored_two_short_polynomial_denominator_of_width_charge
    {K : Type*} [Field K] [IsAlgClosed K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g≤d+2) (tight : 3≤g ∨ c-1+g*g≤d+1) (short₁ : b-a=2*g-1) (short₂ : c-p=2*g-1) :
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
        (∑ i, S i*R i)=1 ∧ (R j).natDegree=(r j).natDegree ∧
        2≤(r j).natDegree ∧ (∀ i, i.val.val<a → (r i).natDegree+2≤(r j).natDegree) ∧
        (∃ k : I, p≤k.val.val ∧ P.x k.val≠0 ∧ (r k).natDegree=(r j).natDegree) ∧
        2*h≤g ∧ (r j).natDegree+2≤d ∧
        ∃ μ : K, μ≠0 ∧ m.denom=X+C ((r j).natDegree:K) ∧ m.num=C μ*X ∧
          τ (X+C ((r j).natDegree:K)) • rationalRead D u =
            RatFunc.C μ • rationalRead Q (parameterShiftVec I (1:K) u) := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ I W L Q D T H h t τ
  obtain ⟨J,onto,guard,r,e,m,j,v,mNZ,pencil,transfer,bezout,pNZ,maximal,
    shiftNZ,mem,line,final,shiftBezout,degreeShift,q₂,headGap,⟨k,kLate,kProper,kDegree⟩,
    half,paid,num⟩ :=
    P.anchored_two_short_polynomial_numerator_of_width_charge anchor origin units top tri large
      a₀ ab bp pc last width tight short₁ short₂ flat₁ flat₂ paid₁ paid₂
  refine ⟨J,onto,guard,r,e,m,j,v,mNZ,pencil,transfer,bezout,pNZ,maximal,
    shiftNZ,mem,line,final,shiftBezout,degreeShift,q₂,headGap,
    ⟨k,kLate,kProper,kDegree⟩,half,paid,P.x k.val,kProper,?_⟩
  let bc := bp.trans pc
  let ac := ab.trans bc
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last)
    flat₁ paid₁ le_rfl (ac.trans last)).2.2
  have detect := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac read
  have qK₂ : 2≤(r k).natDegree := kDegree.symm ▸ q₂
  have qKd : (r k).natDegree≤d := by
    rw [kDegree]
    omega
  have qCast : ((r k).natDegree:K)≠0 := units _ (by omega) qKd
  have hgap (i : I) (hi : i.val.val<a) : (r i).natDegree+2≤(r k).natDegree :=
    (headGap i hi).trans_eq kDegree.symm
  have eq := physicalPrefix_scalar_clock_denominator_of_numerator_X P.primitiveMatrix P.x P.W ac
    detect L r k kProper qK₂ qCast hgap m mNZ num pencil transfer
  rwa [kDegree] at eq

theorem ResidualBand.anchored_two_short_polynomial_denominator
    {K : Type*} [Field K] [IsAlgClosed K] {d g a b p c : ℕ} (P : ResidualBand K d g)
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
        (∑ i, S i*R i)=1 ∧ (R j).natDegree=(r j).natDegree ∧
        2≤(r j).natDegree ∧ (∀ i, i.val.val<a → (r i).natDegree+2≤(r j).natDegree) ∧
        (∃ k : I, p≤k.val.val ∧ P.x k.val≠0 ∧ (r k).natDegree=(r j).natDegree) ∧
        2*h≤g ∧ (r j).natDegree+2≤d ∧
        ∃ μ : K, μ≠0 ∧ m.denom=X+C ((r j).natDegree:K) ∧ m.num=C μ*X ∧
          τ (X+C ((r j).natDegree:K)) • rationalRead D u =
            RatFunc.C μ • rationalRead Q (parameterShiftVec I (1:K) u) := by
  exact P.anchored_two_short_polynomial_denominator_of_width_charge anchor origin units top tri (by omega)
    a₀ ab bp pc last width (Or.inl large) short₁ short₂

end RKResearch.Certified.Graded.Chronological
