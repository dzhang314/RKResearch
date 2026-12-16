module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedStableTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockFirstJet
import RKCert.ReviewedNative.Chronological.AnchoredBlockColumns
import Lean.Elab.Tactic.Omega

public section

/-! # The actual normalized clock first jet of a full paid terminal block -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 2600000

/-- A full flat paid terminal interval supplies its own finite one-shift
predecessor. At the local width charge the actual guarded whole-chain
basis therefore admits the ordinary head normalization, signed degree
bound, and terminal clock first jet on the same rational transfer. -/
theorem ResidualBand.anchored_full_paid_terminal_normalized_clock_jet
    {K : Type*} [Field K] {d g b c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (b₀ : 0<b) (bc : b≤c) (last : c≤d+1)
    (wide : c=b+2*g) (width : c-1+g*g≤d+2) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 b=rowLevel T₀ Y 0 c → g≤rowIngress T₀ 0 b c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D' := prefixPrimitive P.primitiveMatrix P.W c
    let T' := prefixClock P.x P.W c
    let H := D'.ker ⊓ T'.ker
    let h := finrank K H
    let t := g-h
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp D').toMatrix'
    let T := (L.toLinearMap.comp T').toMatrix'
    let x := fun i : I => P.x i.val
    let τ := algebraMap K (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) b),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion bc)) id=1 ∧
        (∀ i : PhysicalPrefix (d+1) b, ∀ j, (U (physicalPrefixInclusion bc i) j).intDegree≤0) ∧
        (∀ i j, (G i j).intDegree≤0) ∧
        (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) ∧
        Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U ∧
        (∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp T') (L.toLinearMap.comp D') J
          LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K))) ∧
        (∀ (u : I → K) (j : Fin r), ((τ ∘ u) ᵥ* U) j≠0 →
          -(↑(c-1+g*g-1) : ℤ)≤(((τ ∘ u) ᵥ* U) j).intDegree) ∧
        let U₂ := properQuadraticLeading x U
        let U₁ := properQuadraticFirstJet x U
        let G₀ := regularTransferLeading G
        let G₁ := regularTransferFirstJet G
        Function.Injective U₂.mulVecLin ∧ IsUnit G₀ ∧
        (∀ i j, (U₂*G₀) i j=x i.val*U₂ i j) ∧
        (∀ i j, ((U₁+(2:K) • U₂)*G₀+U₂*G₁) i j=x i.val*U₁ i j) := by
  classical
  intro T₀ C₀ Y flat paid I W D' T' H h t L Q D T x τ
  have c₀ := b₀.trans_le bc
  have read := (P.weak_plateau_detection tri origin top b₀ bc last flat paid le_rfl
    (bc.trans last)).2.2
  have joint (i : ℕ) (bi : b≤ i) : Disjoint (prefixPrimitive P.primitiveMatrix P.W i).ker
      (prefixErrors P.W i) := P.prefix_primitive_disjoint_of_head_read tri origin bi read
  have vis : Disjoint D'.ker W := joint c bc
  obtain ⟨_,dim,support⟩ := P.anchored_supported_block_kernel tri origin top b₀ bc last flat paid
  obtain ⟨stable,live⟩ := P.anchored_supported_terminal_clock_kernel tri origin top anchor units
    b₀ bc last flat paid
  have live' : h<g := live (by omega)
  have cash : g≤finrank K D'.ker+0 := by
    change finrank K D'.ker=g at dim
    rw [dim,add_zero]
  have noPred : Disjoint (D'.ker.map T') (H.map W.mkQ) := by
    have a := diagonalClock_no_predecessor x D'.ker W.mkQ (by rwa [Submodule.ker_mkQ]) stable
    exact a
  have hidden (z : I → K) (hz : z∈H) (i : I) (hi : i.val.val<b) : z i=0 :=
    congrFun (support z hz.1) (⟨i.val,i.property.1,hi⟩ : PhysicalPrefix (d+1) b)
  have raw := P.anchored_matrix_transfer_with_final_basis_of_width_charge (loss := 0)
    anchor origin units top tri (by omega : 2≤g) b₀ bc last
    (by simpa only [add_zero] using width) (Or.inl large)
    read dim D'.ker le_rfl stable cash live' vis noPred hidden
  obtain ⟨J,ontoJ,split,r,U,G,pos,full,unit,apart,pen,trans,chain,crange,cend⟩ :=
    raw (fun visible J k k₀ kd cover =>
      P.actual_pair_sample_of_full_first anchor origin units top tri b₀ bc
        (le_rfl : c≤c) last wide visible J L.toLinearMap k₀ kd cover flat paid)
  have pMat : T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  have head := physicalPrefix_transfer_rank_retained P.primitiveMatrix tri P.x P.W
    bc b₀ last (fun i bi _ => joint i bi) L U G full unit pMat trans
  obtain ⟨rows,C,unitC,unitG,rangeN,pivot,regN,regM,penN,transN⟩ :=
    physicalPrefix_transfer_regular_gauge P.primitiveMatrix tri P.x P.W bc (joint b le_rfl)
      L 1 U G head unit pen trans
  let N := U*C
  let M := rationalTransferGauge 1 G C
  let σ := parameterShift (t:K)
  let Cs := C.map σ
  let V := chain*Cs
  have unitCs : IsUnit Cs := by
    exact unitC.map σ.toRingHom.mapMatrix
  have fullN : Function.Injective N.mulVecLin := by
    dsimp only [N]
    rw [Matrix.mulVecLin_mul]
    exact full.comp (Matrix.mulVec_injective_iff_isUnit.mpr unitC)
  have apartN : Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range N.mulVecLin) := by
    rwa [rangeN]
  have sameRange : LinearMap.range V.mulVecLin = LinearMap.range chain.mulVecLin := by
    dsimp only [V]
    rw [Matrix.mulVecLin_mul,LinearMap.range_comp,LinearMap.range_eq_top.mpr
      (Matrix.mulVec_surjective_iff_isUnit.mpr unitCs),Submodule.map_top]
  have vend : V.submatrix (fun i => (Fin.last t,i)) id=N.map σ := by
    change (chain*Cs).submatrix (fun i => (Fin.last t,i)) id=(U*C).map σ
    rw [Matrix.submatrix_mul chain Cs _ id _ Function.bijective_id,cend,Matrix.map_mul]
    rfl
  have idEnd : V.submatrix (fun j => (Fin.last t,(rows.trans (physicalPrefixInclusion bc)) j)) id=1 := by
    have eq := congrArg (fun A : Matrix I (Fin r) (RatFunc K) =>
      A.submatrix (rows.trans (physicalPrefixInclusion bc)) id) vend
    rw [Matrix.submatrix_map,pivot] at eq
    have one : (1 : Matrix (Fin r) (Fin r) (RatFunc K)).map σ=1 :=
      map_one σ.toRingHom.mapMatrix
    exact eq.trans one
  let Q' := L.toLinearMap.comp W.mkQ
  let B' := L.toLinearMap.comp D'
  let A' := L.toLinearMap.comp T'
  have ontoQ : Function.Surjective Q' := L.surjective.comp W.mkQ_surjective
  have cardQ := (P.anchored_guarded_endpoint_charges_of_clock_subspace (loss := 0)
    anchor origin units top tri c₀ last J L dim D'.ker le_rfl stable cash split).1
  have cardI : Fintype.card I=c-1 := physical_block_card c₀ last
  have lower (u : I → K) (j : Fin r) (ne : ((τ ∘ u) ᵥ* N) j≠0) :
      -(↑(c-1+g*g-1) : ℤ)≤(((τ ∘ u) ᵥ* N) j).intDegree := by
    have const : σ ∘ (τ ∘ u)=τ ∘ u := funext fun i => σ.commutes (u i)
    have align : ((τ ∘ u) ᵥ* V.submatrix (fun i => (Fin.last t,i)) id) j=
        σ (((τ ∘ u) ᵥ* N) j) := by
      rw [vend]
      exact ((RingHom.map_vecMul σ.toRingHom N (τ ∘ u) j).trans (congrArg
        (fun w => (w ᵥ* N.map σ) j) const)).symm
    have neShift : ((τ ∘ u) ᵥ* V.submatrix (fun i => (Fin.last t,i)) id) j≠0 := by
      rw [align]
      simpa only [map_zero] using σ.injective.ne ne
    have bound := shiftedChain_final_basis_intDegree_lower Q' A' B' J ontoQ ontoJ V
      (rows.trans (physicalPrefixInclusion bc)) idEnd (sameRange.trans crange) cardQ
      (Nat.sub_le g h) (by simpa only [Fintype.card_fin] using pos) u j neShift
    rwa [cardI,align,parameterShift_intDegree] at bound
  have detect := P.prefixErrors_disjoint_restriction_of_head_read tri origin bc read
  obtain ⟨shift,_,cap⟩ :=
    physicalPrefix_errors_and_proper_clock_cap P.primitiveMatrix tri P.x P.W bc
      detect L N M regN regM penN transN
  have paidAt {i : ℕ} (bi : b≤ i) (ii : i≤d+1) : rowKappa T₀ C₀ 0 i+g+1=i :=
    (P.weak_plateau_detection tri origin top b₀ bc last flat paid bi ii).2.1
  have dense : rowKappa T₀ C₀ 0 c=rowKappa T₀ C₀ 0 b+2*g := by
    have a := paidAt le_rfl (bc.trans last)
    have z := paidAt bc last
    omega
  let J₀ := PhysicalInterval (d+1) b c
  let B : Matrix J₀ J₀ K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  obtain ⟨block,_,comm⟩ := full_block_columns B (fun j => P.x j.val)
    (AnchoredRows.full_block P.x T₀ P.primitiveMatrix (P.anchored_rows (e := 0) tri origin top)
      tri b₀ bc last flat wide dense)
  have peak (a : Fin r → K) (nz : a≠0) :
      ∃ i : I, x i≠0 ∧ (N.mulVecLin (τ ∘ a) i).intDegree=2 := by
    obtain ⟨i,_,proper,deg⟩ :=
      physicalPrefix_full_block_proper_degree_two P.primitiveMatrix tri P.x P.W bc b₀ L
        detect support block comm N rows pivot regN cap penN a nz
    exact ⟨i,proper,deg⟩
  obtain ⟨leading,unitLeading,intertwine⟩ := proper_quadratic_leading_transfer x N M regM shift cap peak
  have eig (i : {i : I // x i≠0}) (j : Fin r) :
      (properQuadraticLeading x N*regularTransferLeading M) i j=x i.val*properQuadraticLeading x N i j := by
    simpa only [Matrix.diagonal_mul] using congrArg
      (fun A : Matrix {i : I // x i≠0} (Fin r) K => A i j) intertwine
  have jet := proper_quadratic_first_jet x N M regM shift cap
  exact ⟨J,ontoJ,split,r,N,M,rows,pos,fullN,unitG,apartN,pivot,regN,regM,penN,transN,
    ⟨V,sameRange.trans crange,vend⟩,lower,leading,unitLeading,eig,jet⟩

end RKResearch.Certified.Graded.Chronological
