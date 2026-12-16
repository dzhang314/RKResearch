module

public import RKCert.ReviewedNative.Chronological.AnchoredTwoShortChain
public import RKCert.ReviewedNative.Chronological.RationalPrimitiveColumnProfile

import RKCert.ReviewedNative.Chronological.RationalTransferReflection
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # A primitive polynomial profile of the actual two-short chain -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 2600000

/-- The same actual primitive polynomial profile realizes its top
degree on a proper terminal row, exactly two degrees beyond the
unit-normalized head maximum. Its final-state profile remains the
one of the entire guarded chain. -/
theorem ResidualBand.anchored_two_short_polynomial_chain_with_degree_gap_of_width_charge
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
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
        ∃ k : I, p≤k.val.val ∧ P.x k.val≠0 ∧ (r k).natDegree=(r j).natDegree := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ I W L Q D T H h t τ
  obtain ⟨J,onto,guard,U,G,inj,unit,_,pencil,transfer,V,range,proj,_⟩ :=
    P.anchored_two_short_scalar_chain_of_width_charge anchor origin units top tri large
      a₀ ab bp pc last width tight short₁ short₂ flat₁ flat₂ paid₁ paid₂
  obtain ⟨r,e,s,sNZ,bezout,represent,mNZ,pencil',move⟩ :=
    rational_scalar_transfer_of_polynomial_profile Q T D U G inj unit (pencil 0) transfer
  obtain ⟨j,v,pNZ,maximal,shiftNZ,mem,line,final,shiftBezout⟩ :=
    rational_scalar_chain_final_polynomial_profile U V (t:K) (fun i => (Fin.last t,i)) proj
      r e s sNZ represent bezout
  rw [range] at mem line
  have shiftDegree : ((r j).comp (X+C (t:K))).natDegree=(r j).natDegree := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  refine ⟨J,onto,guard,r,e,_,j,v,mNZ,pencil',move,bezout,pNZ,maximal,
    shiftNZ,mem,line,final,shiftBezout,shiftDegree,?_⟩
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let M := P.primitiveMatrix
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last)
    flat₁ paid₁ le_rfl (ac.trans last)).2.2
  have joint (i : ℕ) (ai : a ≤ i) (_ : i ≤ c) :
      Disjoint (prefixPrimitive M P.W i).ker (prefixErrors P.W i) :=
    P.prefix_primitive_disjoint_of_head_read tri origin ai read
  have errAC := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac read
  have errAB := P.prefixErrors_disjoint_restriction_of_head_read tri origin ab read
  have errBC := P.prefixErrors_disjoint_restriction_of_head_read tri origin bc
    (fun w hw hide => read w hw (fun r hr => hide r ⟨rowPrefix_mono ab hr.1,hr.2⟩))
  have errPC := P.prefixErrors_disjoint_restriction_of_head_read tri origin pc
    (fun w hw hide => read w hw (fun r hr => hide r ⟨rowPrefix_mono (ab.trans bp) hr.1,hr.2⟩))
  have supportB := (P.anchored_supported_block_kernel tri origin top a₀ ab (bc.trans last) flat₁ paid₁).2.2
  have supportC := (P.anchored_supported_block_kernel tri origin top p₀ pc last flat₂ paid₂).2.2
  have pMat : (T.map (algebraMap K (RatFunc K)))*U =
      (RatFunc.X : RatFunc K) • ((D.map (algebraMap K (RatFunc K)))*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pencil
  have full := physicalPrefix_transfer_rank_retained M tri P.x P.W ac a₀ last joint
    L U G inj unit pMat transfer
  obtain ⟨rows,A,_,_,_,pivot,regU,regG,pen,trans⟩ :=
    physicalPrefix_transfer_regular_gauge M tri P.x P.W ac (joint a le_rfl ac)
      L 1 U G full unit pencil transfer
  let U' := U*A
  let G' := rationalTransferGauge 1 G A
  let z (i : I) := U' i 0
  let x (i : I) := P.x i.val
  let i₀ := physicalPrefixInclusion ac (rows 0)
  have fix : z i₀=1 := by
    have e := congrArg (fun V : Matrix (Fin 1) (Fin 1) (RatFunc K) => V 0 0) pivot
    simpa only [z,i₀,U',Matrix.submatrix_apply,Function.Embedding.trans_apply,id_eq,Matrix.one_apply_eq] using e
  obtain ⟨clockErr,_,cap⟩ :=
    physicalPrefix_errors_and_proper_clock_cap M tri P.x P.W ac errAC L U' G' regU regG pen trans
  obtain ⟨_,_,k,kproper,kdeg⟩ := physicalPrefix_supported_two_interval_peak_degrees M tri P.x P.W ab bp pc
    a₀ errAB errBC errPC supportB supportC L z (pen 0) (fun i => regU i 0)
    ⟨rows 0,by rw [show z (physicalPrefixInclusion ac (rows 0))=1 from fix]; exact one_ne_zero,by rw [show z (physicalPrefixInclusion ac (rows 0))=1 from fix,
      RatFunc.intDegree_one]⟩ (fun i hi => cap i hi 0)
  let k' := physicalIntervalInclusion p₀ k
  have zDegree : (z k').intDegree=2 := kdeg
  have zNZ : z k'≠0 := by
    intro zero
    rw [zero,RatFunc.intDegree_zero] at zDegree
    omega
  obtain ⟨_,leadUnit,_⟩ :=
    proper_quadratic_leading_transfer x U' G' regG clockErr cap (fun a nonzero => by
      have aNZ : a 0≠0 := by
        intro zero
        apply nonzero
        funext j
        rw [show j=0 from Subsingleton.elim _ _]
        exact zero
      have caNZ : RatFunc.C (a 0)≠0 :=
        fun zero => aNZ (RatFunc.C_injective (zero.trans (map_zero _).symm))
      refine ⟨k',kproper,?_⟩
      change (∑ j, U' k' j*algebraMap K (RatFunc K) (a j)).intDegree=2
      rw [Fin.sum_univ_one,RatFunc.algebraMap_eq_C]
      change (z k'*RatFunc.C (a 0)).intDegree=2
      rw [RatFunc.intDegree_mul zNZ caNZ,RatFunc.intDegree_C,add_zero,zDegree])
  have capAll (i : I) : (z i).intDegree≤2 := by
    by_cases xp : x i=0
    · exact ((mem_regularRationalRows _).mp (rational_zeroClock_rows_regular x U' G' regG leadUnit clockErr i xp) 0).trans
        (by decide)
    · exact cap i xp 0
  let zScale := s*A 0 0
  have shape (i : I) : z i=zScale*τ (r i) := by
    change (U*A) i 0=zScale*τ (r i)
    rw [Matrix.mul_apply,Fin.sum_univ_one,represent]
    dsimp only [zScale]
    ring
  have scaleNZ : zScale≠0 := by
    intro zero
    have e := shape i₀
    rw [fix,zero,zero_mul] at e
    exact one_ne_zero e
  obtain ⟨_,q2,all,head⟩ := rational_polynomial_profile_degree_gap r z zScale scaleNZ
    shape i₀ k' 2 (by decide) fix zDegree capAll
  have qEq : (r k').natDegree=(r j).natDegree := le_antisymm (maximal k') (all j)
  refine ⟨qEq ▸ q2,?_,k',k.property.1,kproper,qEq⟩
  intro i hi
  have hi' : (z i).intDegree≤0 := regU ⟨i.val,i.property.1,hi⟩ 0
  exact (head i hi').trans_eq qEq

theorem ResidualBand.anchored_two_short_polynomial_chain_with_degree_gap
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
        (∑ i, S i*R i)=1 ∧ (R j).natDegree=(r j).natDegree ∧
        2≤(r j).natDegree ∧ (∀ i, i.val.val<a → (r i).natDegree+2≤(r j).natDegree) ∧
        ∃ k : I, p≤k.val.val ∧ P.x k.val≠0 ∧ (r k).natDegree=(r j).natDegree := by
  exact P.anchored_two_short_polynomial_chain_with_degree_gap_of_width_charge anchor origin units top tri (by omega)
    a₀ ab bp pc last width (Or.inl large) short₁ short₂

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
  obtain ⟨J,onto,guard,r,e,m,j,v,mNZ,pencil,move,bezout,pNZ,maximal,
    shiftNZ,mem,line,final,shiftBezout,degreeShift,_⟩ :=
    P.anchored_two_short_polynomial_chain_with_degree_gap anchor origin units top tri large
      a₀ ab bp pc last width short₁ short₂ flat₁ flat₂ paid₁ paid₂
  exact ⟨J,onto,guard,r,e,m,j,v,mNZ,pencil,move,bezout,pNZ,maximal,
    shiftNZ,mem,line,final,shiftBezout,degreeShift⟩

end RKResearch.Certified.Graded.Chronological
