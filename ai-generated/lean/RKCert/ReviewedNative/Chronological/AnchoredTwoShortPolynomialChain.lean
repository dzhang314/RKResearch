module

public import RKCert.ReviewedNative.Chronological.AnchoredTwoShortChain
public import RKCert.ReviewedNative.Chronological.RationalPrimitiveColumnProfile

public section

/-! # A primitive polynomial profile of the actual two-short chain -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

/-- The actual supported two-short whole-chain line has a primitive
polynomial moving profile. A pivot of maximal degree normalizes its
literal final-state projection after parameter translation. The
untranslated profile and scalar obey the exact original pencil and
transfer; no numerator or denominator shape is assumed. -/
theorem ResidualBand.anchored_two_short_primitive_polynomial_chain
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
        (∑ i, S i*R i)=1 ∧ (R j).natDegree=(r j).natDegree := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ I W L Q D T H h t τ
  obtain ⟨J,onto,guard,U,G,inj,unit,_,pencil,transfer,V,range,proj,_⟩ :=
    P.anchored_two_short_scalar_chain anchor origin units top tri large
      a₀ ab bp pc last width short₁ short₂ flat₁ flat₂ paid₁ paid₂
  obtain ⟨r,e,s,sNZ,bezout,represent,mNZ,pencil',move⟩ :=
    rational_scalar_transfer_of_polynomial_profile Q T D U G inj unit (pencil 0) transfer
  obtain ⟨j,v,pNZ,maximal,shiftNZ,mem,line,final,shiftBezout⟩ :=
    rational_scalar_chain_final_polynomial_profile U V (t:K) (fun i => (Fin.last t,i)) proj
      r e s sNZ represent bezout
  rw [range] at mem line
  refine ⟨J,onto,guard,r,e,_,j,v,mNZ,pencil',move,bezout,pNZ,maximal,
    shiftNZ,mem,line,final,shiftBezout,?_⟩
  rw [natDegree_comp,natDegree_X_add_C,mul_one]

end RKResearch.Certified.Graded.Chronological
