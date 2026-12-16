module

public import RKCert.ReviewedNative.Chronological.AnchoredSecondDeficientPolynomial
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortZeroImage
public import RKCert.ReviewedNative.Chronological.AnchoredScalarProfileClock
public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainScalarExit
import Lean.Elab.Tactic.Omega

public section

/-! # The exact grade-eighteen second-deficient allocation -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 4100000

/-- The full first block and locally full two-row deficient second
block cannot occur at the grade-eighteen terminal cut. The same
normalized polynomial line restores terminal invariance and
supplies the exact scalar profile for the seventeen-input exit. -/
theorem ResidualBand.anchored_third_gain_second_deficient_no_bank
    {K : Type*} [Field K] [IsAlgClosed K] {a b p c : ℕ} (P : ResidualBand K 17 2)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤34 → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c)
    (terminal : c=14) (wide₁ : b=a+4) (wide₂ : c=p+2) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    2≤rowIngress T₀ 0 a b → rowIngress T₀ 0 p c≤1 → False := by
  classical
  subst c
  intro T₀ C₀ Y flat₁ flat₂ paid quota
  have last : 14≤18 := by decide
  have u17 (j : ℕ) (j₀ : 0<j) (jb : j≤17) : (j:K)≠0 := units j j₀ (by omega)
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let I := PhysicalPrefix (17+1) 14
  let J := PhysicalInterval (17+1) p 14
  let M := P.primitiveMatrix
  let W := prefixErrors P.W 14
  let Db := prefixPrimitive M P.W 14
  let Tb := prefixClock P.x P.W 14
  let H : Submodule K (I → K) := Db.ker ⊓ Tb.ker
  let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  let Q' := L.toLinearMap.comp W.mkQ
  let D' := L.toLinearMap.comp Db
  let T' := L.toLinearMap.comp Tb
  let BM : Matrix J J K := M.submatrix Subtype.val Subtype.val
  let B := BM.mulVecLin
  let y (j : J) := P.x j.val
  let f := physicalIntervalInclusion (n := 17+1) (c := 14) p₀
  let E := extendColumn (K := K) f
  let Z := (LinearMap.mulLeft K y).ker.map E
  let x (i : I) := P.x i.val
  let h := finrank K H
  let t := 2-h
  have width : 14-1+2*2+1≤17+2 := by decide
  have tight : 3≤2 ∨ 14-1+2*2+1≤17+1 := Or.inr (by decide)
  have c₀ : 0<14 := a₀.trans_le ac
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last) flat₁ paid le_rfl
    (ac.trans last)).2.2
  have joint := P.prefix_primitive_disjoint_of_head_read tri origin ac read
  have detect := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac read
  have seen (w : Fin (17+1) → K) (hw : w∈P.W)
      (hide : ∀ i : Fin (17+1), i.val<a → w i=0) : w=0 := by
    apply read w hw
    intro v hv
    rw [row_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ia : i.val<a
    · have vanish : M.mulVecLin w i=0 := by
        change ∑ j, P.B i j*w j=0
        exact Finset.sum_eq_zero fun j _ => by
          by_cases ja : j.val<a
          · rw [hide j ja,mul_zero]
          · rw [tri i j (ia.trans_le (Nat.le_of_not_gt ja)),zero_mul]
      rw [vanish,mul_zero]
    · rw [mem_rowPrefix.mp hv.1 i ia,zero_mul]
  obtain ⟨full,comm,dimD,_,included,_,head,_,_,hlt,_⟩ :=
    P.anchored_second_deficient_clock_subspace_of_two anchor origin u17 top tri (by decide)
      a₀ ab bp pc last wide₂ flat₁ flat₂ paid quota
  obtain ⟨G,onto,split,r,e,ratio,j,v,ratioNZ,pencil,transfer,bezout,pNZ,maximal,shiftNZ,mem,line,
    final,shiftBezout,degreeShift,q₂,gap,⟨k,kProper,kDegree⟩,stable,deadIn⟩ :=
    P.anchored_second_deficient_polynomial_chain_of_width_charge anchor origin u17 top tri (by decide)
      a₀ ab bp pc last width tight wide₁ wide₂ flat₁ flat₂ paid quota
  have hidden (z : I → K) (hz : z∈H) (i : I) (hi : i.val.val<a) : z i=0 :=
    congrFun (head z hz.1) ⟨i.val,i.property.1,hi⟩
  have preimage : ∀ v∈B.ker, y*v=0 → ∃ w, y*w=0 ∧ B w=v :=
    full_block_zero_fiber_preimage BM y full comm
  obtain ⟨hZ,zClock,zImage,_⟩ := physicalPrefix_zero_image_of_block_subspace M tri P.x P.W pc p₀
    deadIn included joint full.ge comm preimage
  have early := (P.anchored_supported_block_kernel tri origin top a₀ ab (bc.trans last) flat₁ paid).2.2
  have noPred (a : K) (aNZ : a≠0) (u z : I → K) (hz : z∈Z)
      (pEq : Tb u=a • Db u) (tEq : Tb u=W.mkQ z) : z=0 ∧ u ∘ physicalPrefixInclusion ac=0 := by
    have late : z ∘ physicalPrefixInclusion bc=0 := by
      obtain ⟨v,_,rfl⟩ := hz
      funext i
      change Function.extend f v 0 (physicalPrefixInclusion bc i)=0
      apply Function.extend_apply' _ _ _
      rintro ⟨j,eq⟩
      have e := congrArg (fun i : I => i.val.val) eq
      exact (Nat.not_lt.mpr (bp.trans j.property.1)) (e.symm ▸ i.property.2)
    have dead : x*z=0 := by
      obtain ⟨v,hv,rfl⟩ := hz
      rw [show x*E v=E (y*v) from diagonalClock_extendColumn f x v,show y*v=0 from LinearMap.mem_ker.mp hv,map_zero]
    exact physicalPrefix_no_predecessor_of_supported_earlier M tri P.x P.W ab bc
      detect early a aNZ u z late dead pEq tEq
  let q := (r j).natDegree
  let A := shiftedChainPencil (t := t) Q' T' D' G
  let R (i : I) := (r i).comp (X+C (t:K))
  let S (i : I) := (e i).comp (X+C (t:K))
  obtain ⟨cardQ,atZero,atInfty⟩ :=
    P.anchored_guarded_endpoint_charges_of_clock_subspace (loss := 0) anchor origin u17 top tri
      c₀ last G L dimD Db.ker le_rfl stable (by rw [dimD,add_zero]) split
  have infi : t≤finrank K (affineLeading A shiftedChainVariableRows).mulVecLin.ker :=
    by simpa only [Nat.sub_zero] using atInfty
  have cardPfx : Fintype.card I=13 := physical_block_card c₀ last
  change h<2 at hlt
  have half : h≤1 := by omega
  have ht : t+h=2 := Nat.sub_add_cancel (show h<2 from hlt).le
  have paidQ : q+2≤17 := by
    have cofactor := shiftedChainPencil_scalar_cofactor_cost (t := t) Q' T' D' G
      (L.surjective.comp W.mkQ_surjective) onto cardQ atZero infi ∅ v R S j
      (Finset.notMem_empty _) (fun a ha => (Finset.notMem_empty a ha).elim) shiftNZ
      (LinearMap.mem_ker.mp mem) line final shiftBezout
    change (R j).natDegree+(∅ : Finset K).card+(t-1)+(t-1)+Fintype.card (Fin h)+1 ≤ Fintype.card I+t*2 at cofactor
    rw [degreeShift,Fintype.card_fin,Finset.card_empty,cardPfx] at cofactor
    have tt : t*2=t+t := Nat.mul_two t
    omega
  have num := physicalPrefix_scalar_numerator_of_zero_image M P.x P.W L Z joint zImage hZ zClock
    (fun a nz u z hz pe te => (noPred a nz u z hz pe te).1) r e q maximal (fun k pos le => u17 k pos (le.trans paidQ)) bezout ratio ratioNZ pencil transfer
  have qK₂ : 2≤(r k).natDegree := kDegree.symm ▸ q₂
  have qCast : ((r k).natDegree:K)≠0 := units _ (by omega) (by rw [kDegree]; omega)
  have gapK (i : I) (hi : i.val.val<a) : (r i).natDegree+2≤(r k).natDegree :=
    (gap i hi).trans_eq kDegree.symm
  have scalar0 := (physicalPrefix_scalar_clock_denominator_of_numerator_X M P.x P.W ac detect L
    r k kProper qK₂ qCast gapK ratio ratioNZ num pencil transfer).2.2
  rw [kDegree] at scalar0
  have pred (ν : K) (nz : ν≠0) (u z : I → K) (hz : z∈H)
      (pEq : Tb u=ν • Db u) (tEq : Tb u=W.mkQ z) :
      z=0 ∧ ∀ i : I, i.val.val<a → u i=0 := by
    obtain ⟨pure,pre⟩ := noPred ν nz u z (hZ hz) pEq tEq
    exact ⟨pure,fun i hi => congrFun pre ⟨i.val,i.property.1,hi⟩⟩
  exact P.anchored_third_gain_scalar_profile_no_bank anchor origin units top tri a₀ ac seen L
    dimD half stable hidden pred G onto split r e j v (P.x k.val) kProper q₂ maximal gap bezout
    pencil scalar0 shiftNZ degreeShift shiftBezout (LinearMap.mem_ker.mp mem) line final

end RKResearch.Certified.Graded.Chronological
