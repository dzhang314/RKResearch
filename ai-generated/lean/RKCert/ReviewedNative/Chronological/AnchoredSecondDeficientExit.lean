module

public import RKCert.ReviewedNative.Chronological.AnchoredSecondDeficientPolynomial
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortZeroImage
public import RKCert.ReviewedNative.Chronological.AnchoredScalarProfileClock
public import RKCert.ReviewedNative.Chronological.AnchoredFirstDeficientScalarExit
import RKCert.ReviewedNative.Chronological.AnchoredScalarCofactorExit
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The actual second-deficient scalar bank is impossible -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial Reverse

set_option maxHeartbeats 4300000

/-- A fully supported full first block and locally full
second-deficient interval cannot occupy the exact two-slack bank.
The scalar leading vector pays the full terminal clock invariance;
the literal zero fiber, cofactor, and actual retained suffix are
the same shared mechanism as in the two-supported-short case. -/
theorem ResidualBand.anchored_second_deficient_no_bank
    {K : Type*} [Field K] [IsAlgClosed K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (terminal : c=g*g+5*g) (wide₁ : b=a+2*g) (wide₂ : c=p+2*(g-1)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → rowIngress T₀ 0 p c≤g-1 →
    ((∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) →
    False := by
  classical
  intro T₀ C₀ Y H flat₁ flat₂ paid quota policy
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let I := PhysicalPrefix (d+1) c
  let J := PhysicalInterval (d+1) p c
  let M := P.primitiveMatrix
  let W := prefixErrors P.W c
  let Db := prefixPrimitive M P.W c
  let Tb := prefixClock P.x P.W c
  let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  let Q' := L.toLinearMap.comp W.mkQ
  let D' := L.toLinearMap.comp Db
  let T' := L.toLinearMap.comp Tb
  let BM : Matrix J J K := M.submatrix Subtype.val Subtype.val
  let B := BM.mulVecLin
  let y (j : J) := P.x j.val
  let f := physicalIntervalInclusion (n := d+1) (c := c) p₀
  let E := extendColumn (K := K) f
  let Z := (LinearMap.mulLeft K y).ker.map E
  let x (i : I) := P.x i.val
  let h := finrank K H
  let t := g-h
  let m := 2*g*g+5*g-1
  let τ := algebraMap K[X] (RatFunc K)
  have width : c-1+g*g+1≤d+2 := by
    rw [terminal]
    have sum : 2*g*g=g*g+g*g := by ring
    rw [sum] at near
    omega
  have c₀ : 0<c := a₀.trans_le ac
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last) flat₁ paid le_rfl
    (ac.trans last)).2.2
  have joint := P.prefix_primitive_disjoint_of_head_read tri origin ac read
  have detect := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac read
  have seen (w : Fin (d+1) → K) (hw : w∈P.W)
      (hide : ∀ i : Fin (d+1), i.val<a → w i=0) : w=0 := by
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
    P.anchored_second_deficient_clock_subspace anchor origin units top tri large
      a₀ ab bp pc last wide₂ flat₁ flat₂ paid quota
  obtain ⟨G,onto,split,r,e,ratio,j,v,ratioNZ,pencil,transfer,bezout,pNZ,maximal,shiftNZ,mem,line,
    final,shiftBezout,degreeShift,q₂,gap,⟨k,kProper,kDegree⟩,stable,deadIn⟩ :=
    P.anchored_second_deficient_polynomial_chain anchor origin units top tri large
      a₀ ab bp pc last width wide₁ wide₂ flat₁ flat₂ paid quota
  have hidden (z : I → K) (hz : z∈H) (i : I) (hi : i.val.val<a) : z i=0 :=
    congrFun (head z hz.1) ⟨i.val,i.property.1,hi⟩
  have preimage : ∀ v∈B.ker, y*v=0 → ∃ w, y*w=0 ∧ B w=v :=
    full_block_zero_fiber_preimage BM y full comm
  obtain ⟨hZ,zClock,zImage,zDim⟩ := physicalPrefix_zero_image_of_block_subspace M tri P.x P.W pc p₀
    deadIn included joint full.ge comm preimage
  have dimT : finrank K Tb.ker=g := by
    have ontoT : Function.Surjective Tb :=
      P.prefix_clock_onto anchor origin (fun j => units _ (by omega) (by omega)) c
    have ontoD : Function.Surjective Db :=
      (P.anchored_prefix_primitive_duality origin top tri c₀ last).2.2
    have tp := Tb.finrank_range_add_finrank_ker
    have dp := Db.finrank_range_add_finrank_ker
    change finrank K Db.ker=g at dimD
    rw [LinearMap.range_eq_top.mpr ontoT,finrank_top] at tp
    rw [LinearMap.range_eq_top.mpr ontoD,finrank_top,dimD] at dp
    exact Nat.add_left_cancel (tp.trans dp.symm)
  have half : 2*h≤g := zDim.le.trans ((Submodule.finrank_mono zClock).trans_eq dimT)
  have early := (P.anchored_supported_block_kernel tri origin top a₀ ab (bc.trans last) flat₁ paid).2.2
  have noPred (a : K) (aNZ : a≠0) (u z : I → K) (hz : z∈Z)
      (pEq : Tb u=a • Db u) (tEq : Tb u=W.mkQ z) : z=0 := by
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
    exact (physicalPrefix_no_predecessor_of_supported_earlier M tri P.x P.W ab bc
      detect early a aNZ u z late dead pEq tEq).1
  let q := (r j).natDegree
  let A := shiftedChainPencil (t := t) Q' T' D' G
  let R (i : I) := (r i).comp (X+C (t:K))
  let S (i : I) := (e i).comp (X+C (t:K))
  obtain ⟨cardQ,atZero,atInfty⟩ :=
    P.anchored_guarded_endpoint_charges_of_clock_subspace (loss := 0) anchor origin units top tri
      c₀ last G L dimD Db.ker le_rfl stable (by rw [dimD,add_zero]) split
  have infi : t≤finrank K (affineLeading A shiftedChainVariableRows).mulVecLin.ker :=
    by simpa only [Nat.sub_zero] using atInfty
  have cardPfx : Fintype.card I=c-1 := physical_block_card c₀ last
  have cardI : Fintype.card I+1=c :=
    (congrArg (fun n => n+1) cardPfx).trans (Nat.sub_add_cancel c₀)
  have ht : t+h=g := Nat.sub_add_cancel (show h<g from hlt).le
  have t₀ : 0<t := Nat.sub_pos_of_lt (show h<g from hlt)
  have charge (bad : Finset K) (off : 0∉bad) (high : ∀ n∈bad, 2≤finrank K (A.map (evalRingHom n)).mulVecLin.ker) :
      q+bad.card+5≤m ∧ q+bad.card+2*g+h*(g-1)≤m+1 := by
    have cost := shiftedChainPencil_scalar_cofactor_cost (t := t) Q' T' D' G
      (L.surjective.comp W.mkQ_surjective) onto cardQ atZero infi bad v R S j off high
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
  have md : m≤d := by dsimp only [m]; omega
  have paidQ : q+2≤d := by
    have cap := (charge ∅ (Finset.notMem_empty _) (fun a h => (Finset.notMem_empty a h).elim)).1
    rw [Finset.card_empty,add_zero] at cap
    omega
  have num := physicalPrefix_scalar_numerator_of_zero_image M P.x P.W L Z joint zImage hZ zClock
    noPred r e q maximal (fun k pos le => units k pos (le.trans paidQ)) bezout ratio ratioNZ pencil transfer
  have qK₂ : 2≤(r k).natDegree := kDegree.symm ▸ q₂
  have qCast : ((r k).natDegree:K)≠0 := units _ (by omega) (by rw [kDegree]; omega)
  have gapK (i : I) (hi : i.val.val<a) : (r i).natDegree+2≤(r k).natDegree :=
    (gap i hi).trans_eq kDegree.symm
  have scalar0 := (physicalPrefix_scalar_clock_denominator_of_numerator_X M P.x P.W ac detect L
    r k kProper qK₂ qCast gapK ratio ratioNZ num pencil transfer).2.2
  rw [kDegree] at scalar0
  obtain ⟨edgeSet,cap,edges⟩ := P.anchored_retained_scalar_edges_of_profile anchor origin units top tri
    large near ac seen G L split hidden half policy r q (P.x k.val) kProper q₂ ⟨e,bezout⟩ pencil scalar0 charge
  exact P.retained_scalar_suffix_contradiction anchor origin units top tri a₀ ac last md seen
    r (P.x k.val) edgeSet kProper q₂ cap maximal gap edges

end RKResearch.Certified.Graded.Chronological
