module

public import RKCert.ReviewedNative.Chronological.AnchoredSecondDeficientTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredSecondDeficientRank
public import RKCert.ReviewedNative.Chronological.RationalPrimitiveColumnProfile
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The actual second-deficient polynomial profile and restored terminal clock -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial Reverse

set_option maxHeartbeats 4000000

/-- The actual second-deficient transfer is a primitive polynomial
line, with an attained proper quadratic row and a two-degree head
gap. Its same quadratic leading column promotes the one-codimension
terminal clock subspace to the whole primitive kernel and places the
entire dead space in the supported last block. -/
theorem ResidualBand.anchored_second_deficient_polynomial_chain_of_width_charge
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g+1≤d+2) (tight : 3≤g ∨ c-1+g*g+1≤d+1) (wide₁ : b=a+2*g) (wide₂ : c=p+2*(g-1)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → rowIngress T₀ 0 p c≤g-1 →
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
        (∃ k : I, P.x k.val≠0 ∧ (r k).natDegree=(r j).natDegree) ∧
        let D' := prefixPrimitive P.primitiveMatrix P.W c
        let J' := PhysicalInterval (d+1) p c
        let B := (P.primitiveMatrix.submatrix (Subtype.val : J' → Fin (d+1)) Subtype.val).mulVecLin
        let E' := extendColumn (K := K) (physicalIntervalInclusion (n := d+1) (c := c)
          (a₀.trans_le (ab.trans bp)))
        (∀ v∈D'.ker, (fun i : I => P.x i.val)*v∈D'.ker) ∧ H≤B.ker.map E' := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid quota I W L Q D T H h t τ
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let M := P.primitiveMatrix
  obtain ⟨J,onto,guard,r,U,G,pos,inj,unit,_,pencil,transfer,V,range,proj⟩ :=
    P.anchored_second_deficient_matrix_transfer_with_final_basis_of_width_charge anchor origin units top tri large
      a₀ ab bp pc last width tight wide₁ wide₂ flat₁ flat₂ paid quota
  obtain ⟨rBound,rows,A,_,pivot,regU,_,_,_,cap,zeros,_,peak,leadKer,leadClock⟩ :=
    P.anchored_second_deficient_normalized_rank_of_two anchor origin units top tri large
      a₀ ab bp pc last wide₁ wide₂ L U G inj unit flat₁ flat₂ paid quota pencil transfer
  have rOne : r=1 := Nat.le_antisymm (by simpa only [Fintype.card_fin] using rBound) pos
  subst r
  let U' := U*A
  let M' := rationalTransferGauge 1 G A
  let z (i : I) := U' i 0
  let x (i : I) := P.x i.val
  let v (i : I) := infinityResidue (quadraticGrowthScale K*z i)
  let i₀ := physicalPrefixInclusion ac (rows 0)
  have fix : z i₀=1 := by
    have e := congrArg (fun V : Matrix (Fin 1) (Fin 1) (RatFunc K) => V 0 0) pivot
    simpa only [z,i₀,U',Matrix.submatrix_apply,Function.Embedding.trans_apply,id_eq,Matrix.one_apply_eq] using e
  let u : Fin 1 → K := fun _ => 1
  have u₀ : u≠0 := fun eq => one_ne_zero (congrFun eq 0)
  obtain ⟨k,proper,grow⟩ := peak u u₀
  let k' := physicalPrefixInclusion bc k
  have zDegree : (z k').intDegree=2 := by
    change (∑ j, U' k' j*algebraMap K (RatFunc K) (u j)).intDegree=2 at grow
    simpa only [Fin.sum_univ_one,u,map_one,mul_one,z] using grow
  have zNZ : z k'≠0 := by
    intro eq
    rw [eq,RatFunc.intDegree_zero] at zDegree
    omega
  have vNZ : v k'≠0 := by
    have d : (quadraticGrowthScale K*z k').intDegree=0 := by
      rw [RatFunc.intDegree_mul quadraticGrowthScale_ne_zero zNZ,quadraticGrowthScale_intDegree,zDegree]
      decide
    exact infinityResidue_ne_zero_of_degree_zero (mul_ne_zero quadraticGrowthScale_ne_zero zNZ) d
  let μ := P.x k.val
  have clock (i : I) (proper : x i≠0) : v i*regularTransferLeading M' 0 0=x i*v i := by
    have e := leadClock i proper 0
    simpa only [Fin.sum_univ_one,Matrix.map_apply,v,z,U',M'] using e
  have transferAtPeak : regularTransferLeading M' 0 0=μ := by
    apply mul_left_cancel₀ vNZ
    rw [clock k' proper,mul_comm]
    rfl
  have eig : x*v=μ • v := by
    funext i
    change x i*v i=μ*v i
    by_cases live : x i=0
    · have small : rationalGrowthBelow (quadraticGrowthScale K) 0 :=
        Or.inr (by rw [quadraticGrowthScale_intDegree]; decide)
      have regular := (mem_regularRationalRows _).mp (zeros i live) 0
      have zero : v i=0 := infinityResidue_eq_zero_of_below (by
        simpa only [add_zero] using small.mul regular)
      rw [zero,mul_zero,mul_zero]
    · rw [← clock i live,transferAtPeak,mul_comm]
  let Db := prefixPrimitive M P.W c
  let J' := PhysicalInterval (d+1) p c
  let B : (J' → K) →ₗ[K] (J' → K) := (M.submatrix Subtype.val Subtype.val).mulVecLin
  let f := physicalIntervalInclusion (n := d+1) (c := c) p₀
  let E' := extendColumn (K := K) f
  let S := B.ker.map E'
  obtain ⟨_,_,dimD,dimS,incl,stay,_,_,dead,_,_⟩ :=
    P.anchored_second_deficient_clock_subspace_of_two anchor origin units top tri large a₀ ab bp pc last wide₂
      flat₁ flat₂ paid quota
  have mask (w : I → K) (hw : w∈S) : w k'=0 := by
    obtain ⟨q,_,rfl⟩ := hw
    change Function.extend f q 0 k'=0
    apply Function.extend_apply' _ _ _
    rintro ⟨j,eq⟩
    have e := congrArg (fun i : I => i.val.val) eq
    exact (Nat.not_lt.mpr (bp.trans j.property.1)) (e.symm ▸ k.property.2)
  have notInside : v∉S := fun hS => vNZ (mask v hS)
  let Line := Submodule.span K {v}
  have lineD : Line≤Db.ker := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (leadKer 0))
  have dimSum : finrank K (S⊔Line : Submodule K (I → K))=g := by
    have dis : Disjoint S Line := Submodule.disjoint_span_singleton_of_notMem notInside
    have d := S.finrank_sup_add_finrank_inf_eq Line
    have lineRank : finrank K Line=1 := finrank_span_singleton (fun eq => vNZ (congrFun eq k'))
    change finrank K S=g-1 at dimS
    rw [dis.eq_bot,finrank_bot,add_zero,dimS,lineRank] at d
    exact d.trans (Nat.sub_add_cancel (by omega : 1≤g))
  have split : S⊔Line=Db.ker :=
    Submodule.eq_of_le_of_finrank_le (sup_le incl lineD) (dimD.trans_le dimSum.ge)
  have stable (w : I → K) (hw : w∈Db.ker) : x*w∈Db.ker := by
    obtain ⟨s,hs,m,hm,rfl⟩ := Submodule.mem_sup.mp (split.symm ▸ hw)
    rw [mul_add]
    refine Db.ker.add_mem (incl (stay s hs)) (lineD ?_)
    obtain ⟨α,e⟩ := Submodule.mem_span_singleton.mp hm
    let X := LinearMap.mulLeft K x
    change X m∈Line
    rw [← e,map_smul,show X v=μ • v from eig]
    exact Line.smul_mem _ (Line.smul_mem _ (Submodule.subset_span (Set.mem_singleton v)))
  have deadIn : H≤S := by
    intro w hw
    obtain ⟨s,hs,m,hm,eq⟩ := Submodule.mem_sup.mp (split.symm ▸ hw.1)
    obtain ⟨α,e⟩ := Submodule.mem_span_singleton.mp hm
    have xw : μ*w k'=0 := congrFun (dead w hw) k'
    have w0 : w k'=0 := (mul_eq_zero.mp xw).resolve_left proper
    have sum : s k'+m k'=w k' := congrFun eq k'
    have mv : α*v k'=m k' := congrFun e k'
    rw [mask s hs,w0,zero_add,← mv] at sum
    have α₀ : α=0 := (mul_eq_zero.mp sum).resolve_right vNZ
    rw [← eq,← e,α₀,zero_smul,add_zero]
    exact hs
  obtain ⟨r,e,s,sNZ,bezout,represent,mNZ,pencil',move⟩ :=
    rational_scalar_transfer_of_polynomial_profile Q T D U G inj unit (pencil 0) transfer
  obtain ⟨j,vShift,pNZ,maximal,shiftNZ,mem,line,final,shiftBezout⟩ :=
    rational_scalar_chain_final_polynomial_profile U V (t:K) (fun i => (Fin.last t,i)) proj
      r e s sNZ represent bezout
  rw [range] at mem line
  have shiftDegree : ((r j).comp (X+C (t:K))).natDegree=(r j).natDegree := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  let scale := s*A 0 0
  have shape (i : I) : z i=scale*τ (r i) := by
    change (U*A) i 0=scale*τ (r i)
    rw [Matrix.mul_apply,Fin.sum_univ_one,represent]
    dsimp only [scale]
    ring
  have scaleNZ : scale≠0 := by
    intro zero
    have e := shape i₀
    rw [fix,zero,zero_mul] at e
    exact one_ne_zero e
  obtain ⟨_,q₂,all,head⟩ := rational_polynomial_profile_degree_gap r z scale scaleNZ
    shape i₀ k' 2 (by decide) fix zDegree (fun i => cap i 0)
  have qEq : (r k').natDegree=(r j).natDegree := le_antisymm (maximal k') (all j)
  refine ⟨J,onto,guard,r,e,_,j,vShift,mNZ,pencil',move,bezout,pNZ,maximal,shiftNZ,mem,line,final,
    shiftBezout,shiftDegree,qEq ▸ q₂,?_,⟨k',proper,qEq⟩,stable,deadIn⟩
  intro i hi
  exact (head i (regU ⟨i.val,i.property.1,hi⟩ 0)).trans_eq qEq

theorem ResidualBand.anchored_second_deficient_polynomial_chain
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g+1≤d+2) (wide₁ : b=a+2*g) (wide₂ : c=p+2*(g-1)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → rowIngress T₀ 0 p c≤g-1 →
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
        (∃ k : I, P.x k.val≠0 ∧ (r k).natDegree=(r j).natDegree) ∧
        let D' := prefixPrimitive P.primitiveMatrix P.W c
        let J' := PhysicalInterval (d+1) p c
        let B := (P.primitiveMatrix.submatrix (Subtype.val : J' → Fin (d+1)) Subtype.val).mulVecLin
        let E' := extendColumn (K := K) (physicalIntervalInclusion (n := d+1) (c := c)
          (a₀.trans_le (ab.trans bp)))
        (∀ v∈D'.ker, (fun i : I => P.x i.val)*v∈D'.ker) ∧ H≤B.ker.map E' := by
  exact P.anchored_second_deficient_polynomial_chain_of_width_charge anchor origin units top tri (by omega)
    a₀ ab bp pc last width (Or.inl large) wide₁ wide₂

end RKResearch.Certified.Graded.Chronological
