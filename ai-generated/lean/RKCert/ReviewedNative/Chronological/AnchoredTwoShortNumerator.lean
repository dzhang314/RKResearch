module

public import RKCert.ReviewedNative.Chronological.AnchoredScalarProfileClock

public import RKCert.ReviewedNative.Chronological.AnchoredTwoShortCofactor
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortZeroImage
public import RKCert.ReviewedNative.Chronological.RationalScalarNumerator
import Lean.Elab.Tactic.Omega

public section

/-! # The actual supported scalar numerator has no excess roots -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 3000000

/-- Over an algebraically closed bank field, the actual primitive
scalar profile in the two-short allocation has numerator dividing
the parameter. The same whole-chain cofactor charges pay the
necessary finite cast range, even in positive characteristic. -/
theorem ResidualBand.anchored_two_short_polynomial_numerator_of_width_charge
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
        2*h≤g ∧ (r j).natDegree+2≤d ∧ m.num∣(X : K[X]) := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ I W L Q D T H h t τ
  obtain ⟨J,onto,guard,r,e,m,j,v,mNZ,pencil,transfer,bezout,pNZ,maximal,shiftNZ,mem,line,
    final,shiftBezout,degreeShift,q₂,headCap,peak⟩ :=
    P.anchored_two_short_polynomial_chain_with_degree_gap_of_width_charge anchor origin units top tri large
      a₀ ab bp pc last width tight short₁ short₂ flat₁ flat₂ paid₁ paid₂
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let M := P.primitiveMatrix
  let Q' := L.toLinearMap.comp W.mkQ
  let D' := L.toLinearMap.comp (prefixPrimitive M P.W c)
  let C' := L.toLinearMap.comp (prefixClock P.x P.W c)
  let R (i : I) := (r i).comp (X+C (t:K))
  let S (i : I) := (e i).comp (X+C (t:K))
  -- The next use of stable existence supplies only a physical subspace
  -- identity, which is independent of its choice of moving basis.
  obtain ⟨_,_,_,U,G,inj,unit,_,pen,tr,_,_,_,_⟩ :=
    P.anchored_two_short_scalar_chain_of_width_charge anchor origin units top tri large
      a₀ ab bp pc last width tight short₁ short₂ flat₁ flat₂ paid₁ paid₂
  obtain ⟨hZ,zClock,zImage,half,noPred⟩ :=
    P.anchored_supported_short_guarded_zero_image tri origin top anchor units
      a₀ ab bp pc last (by omega) short₂ L U G inj unit flat₁ flat₂ paid₁ paid₂ pen tr
  obtain ⟨cardQ,zero,infi⟩ :=
    P.anchored_supported_guarded_endpoint_charges anchor origin units top tri p₀ pc last
      J L flat₂ paid₂ guard
  have cost := shiftedChainPencil_scalar_cofactor_cost (t := t) Q' C' D' J
    (L.surjective.comp W.mkQ_surjective) onto cardQ zero infi ∅ v R S j (Finset.notMem_empty _)
    (fun a ha => (Finset.notMem_empty a ha).elim) shiftNZ (LinearMap.mem_ker.mp mem) line final shiftBezout
  rw [Fintype.card_fin,degreeShift,Finset.card_empty,add_zero] at cost
  have c₀ : 0<c := a₀.trans_le ac
  have countI : Fintype.card I=c-1 := physical_block_card c₀ last
  have cardI : Fintype.card I+1=c :=
    (congrArg (fun n => n+1) countI).trans (Nat.sub_add_cancel c₀)
  have half' : 2*h≤g := half
  have hlt : h<g := by omega
  have ht : t+h=g := Nat.sub_add_cancel hlt.le
  have t₀ : 0<t := Nat.sub_pos_of_lt hlt
  have raw : (r j).natDegree+0+(t-1)+(t-1)+h+1≤Fintype.card I+t*g := by
    rw [add_zero]
    exact cost
  have budget := shiftedChainPencil_scalar_cofactor_rank_budget t₀ ht cardI raw
  have paid : (r j).natDegree+2≤d := by
    clear * - budget width large tight c₀
    rcases tight with big|strict <;> omega
  refine ⟨J,onto,guard,r,e,m,j,v,mNZ,pencil,transfer,bezout,pNZ,maximal,shiftNZ,mem,line,final,
    shiftBezout,degreeShift,q₂,headCap,peak,half,paid,?_⟩
  let Z := (LinearMap.mulLeft K (fun k : PhysicalInterval (d+1) p c => P.x k.val)).ker.map
    (extendColumn (K := K) (physicalIntervalInclusion (n := d+1) (c := c) p₀))
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last)
    flat₁ paid₁ le_rfl (ac.trans last)).2.2
  exact physicalPrefix_scalar_numerator_of_zero_image M P.x P.W L Z
    (P.prefix_primitive_disjoint_of_head_read tri origin ac read) zImage hZ zClock
    (fun n nz u z hz pe eq => (noPred n nz u z hz pe eq).1) r e (r j).natDegree maximal
    (fun n pos hi => units n pos (hi.trans paid)) bezout m mNZ pencil transfer

theorem ResidualBand.anchored_two_short_polynomial_numerator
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
        2*h≤g ∧ (r j).natDegree+2≤d ∧ m.num∣(X : K[X]) := by
  exact P.anchored_two_short_polynomial_numerator_of_width_charge anchor origin units top tri (by omega)
    a₀ ab bp pc last width (Or.inl large) short₁ short₂

end RKResearch.Certified.Graded.Chronological
