module

public import RKCert.ReviewedNative.Chronological.AnchoredRationalEndpointPlane
public import RKCert.ReviewedNative.Chronological.AnchoredFirstDeficientPrefixRank
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixTransferGauge
public import RKCert.ReviewedNative.Chronological.RationalEndpointBasis
public import RKCert.ReviewedNative.Chronological.RationalSampledTransfer
import RKCert.ReviewedNative.Chronological.AnchoredGenericPencilRank
import RKCert.ReviewedNative.Chronological.RationalTransferCoordinates
import Lean.Elab.Tactic.Omega

public section

/-! # The terminal degree charge on the actual first-deficient normalized plane -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix
open scoped Matrix

private theorem physical_prefix_card {n c : ℕ} (hc : c ≤ n) :
    Fintype.card (PhysicalPrefix n c) = c-1 := by
  let f : PhysicalPrefix n c ≃ Fin (c-1) :=
    { toFun := fun i => ⟨i.val.val-1, by have := i.property; omega⟩
      invFun := fun i => ⟨⟨1+i.val,by omega⟩,by dsimp only; omega⟩
      left_inv := fun i => Subtype.ext (Fin.ext (Nat.add_sub_of_le i.property.1))
      right_inv := fun i => Fin.ext (Nat.add_sub_cancel_left 1 i.val) }
  exact (Fintype.card_congr f).trans (Fintype.card_fin _)

/-- Normalize the actual first-deficient terminal transfer through
its literal paid earlier pivots. In addition to the paid denominator
degree, retain the basis of the entire guarded chain kernel and the
exact literal projection of that basis onto the same shifted U. -/
theorem ResidualBand.first_deficient_regular_transfer_with_terminal_degree_and_final_basis_of_rational_kernel
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0 = 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (large : 2≤g) (near : 2*g*g+5*g ≤ d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
      IsCompl G.ker H →
      let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
      let B := (L.toLinearMap.comp D).toMatrix'
      let C := (L.toLinearMap.comp T).toMatrix'
      let b := g*g+3*g
      let hbc : b ≤ c := by dsimp [b,c]; omega
      let t := g-finrank K H
      let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
        (L.toLinearMap.comp T) (L.toLinearMap.comp D) G
      1≤finrank (RatFunc K) (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker →
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (M : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) b),
        0 < r ∧ Function.Injective U.mulVecLin ∧ IsUnit M ∧
        Disjoint ((rationalRead B).ker ⊓ (rationalRead C).ker) (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hbc)) id = 1 ∧
        (∀ i : PhysicalPrefix (d+1) b, ∀ j, (U ((physicalPrefixInclusion hbc) i) j).intDegree ≤ 0) ∧
        (∀ i j, (M i j).intDegree ≤ 0) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel C B 0) ∧
        ((Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift (1:K))) * M =
          (C.map (algebraMap K (RatFunc K))) * U) ∧
        (∃ chain : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          LinearMap.range chain.mulVecLin = (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker ∧
          chain.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K))) ∧
        ∀ (u : I → K) (j : Fin r), ((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j ≠ 0 →
          -(↑(2*g*g+5*g-2) : ℤ) ≤ (((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j).intDegree := by
  classical
  intro T₀ C₀ e c I W D T H short split Q B C b hbc t A paidKernel
  let X := L.toLinearMap.comp W.mkQ
  let Y := L.toLinearMap.comp T
  let Z := L.toLinearMap.comp D
  have Lker : L.toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr L.injective
  have dKer : Z.ker=D.ker := LinearMap.ker_comp_of_ker_eq_bot _ Lker
  have tKer : Y.ker=T.ker := LinearMap.ker_comp_of_ker_eq_bot _ Lker
  have qKer : X.ker=W :=
    (LinearMap.ker_comp_of_ker_eq_bot _ Lker).trans (Submodule.ker_mkQ W)
  have joint : Disjoint Z.ker X.ker := by
    rw [dKer,qKer]
    exact (P.first_deficient_prefix_pencil tri origin top large near short).2.1
  have guard : IsCompl G.ker (Z.ker ⊓ Y.ker : Submodule K (I → K)) := by
    rw [dKer,tKer]
    exact split
  have leading : Disjoint (Z.ker.map Y) ((Z.ker ⊓ Y.ker : Submodule K (I → K)).map X) := by
    rw [dKer,tKer]
    change Disjoint (D.ker.map (L.toLinearMap.comp T)) (H.map (L.toLinearMap.comp W.mkQ))
    rw [Submodule.map_comp,Submodule.map_comp]
    exact Submodule.disjoint_map L.injective (P.first_deficient_clock_no_predecessor tri origin top large near short)
  have cash : finrank (RatFunc K) (rationalPencilKernel C B 0)≤
      finrank K (Z.ker ⊓ Y.ker : Submodule K (I → K))+t := by
    have dim := (P.first_deficient_prefix_kernel tri origin top large near short).2
    change finrank K D.ker=g at dim
    have hle : finrank K H≤g :=
      (Submodule.finrank_mono (inf_le_left : H≤D.ker)).trans_eq dim
    rw [dKer,tKer,show finrank K H+t=g from Nat.add_sub_of_le hle]
    exact P.first_deficient_rational_pencil_finrank tri origin top large near L short
  obtain ⟨R,nz,rK,apart,⟨move,emove⟩,⟨last,elast⟩⟩ :=
    shiftedChainPencil_moving_plane_with_final_equiv_of_rational_kernel X Y Z G
      joint guard leading cash paidKernel
  obtain ⟨pos,U,M,full,rng,unit,pencil,transfer⟩ :=
    rationalPencil_transfer_coordinates Q C B 1 R nz rK move emove
  have large' : 2 ≤ g := large
  have headFull := P.first_deficient_transfer_full_on_normalizing_prefix
    tri origin top large' near L U M full unit short pencil transfer
  have detect : Disjoint (prefixPrimitive P.primitiveMatrix P.W b).ker (prefixErrors P.W b) :=
    P.first_deficient_prefix_primitive_detects_errors tri origin top large' near le_rfl short
  obtain ⟨rows,Dg,unitDg,unitM,newRange,pivot,regU,regM,newPencil,newTransfer⟩ :=
    physicalPrefix_transfer_regular_gauge P.primitiveMatrix tri P.x P.W hbc detect L
      1 U M headFull unit pencil transfer
  let V := U*Dg
  let M' := rationalTransferGauge 1 M Dg
  have same : LinearMap.range V.mulVecLin = R := newRange.trans rng
  have fullV : Function.Injective V.mulVecLin := by
    change Function.Injective (U*Dg).mulVecLin
    rw [Matrix.mulVecLin_mul]
    exact full.comp (Matrix.mulVec_injective_iff_isUnit.mpr unitDg)
  have apartV : Disjoint ((rationalRead B).ker ⊓ (rationalRead C).ker) (LinearMap.range V.mulVecLin) := by
    rwa [same]
  obtain ⟨chain,chainRange,proj,ident⟩ :=
    guardedRationalChain_lift_shifted_basis (t := t) X Y Z G R V same
      (rows.trans (physicalPrefixInclusion hbc)) pivot last elast
  have ontoX : Function.Surjective X := L.surjective.comp (Submodule.mkQ_surjective W)
  have ontoD : Function.Surjective D := (P.first_deficient_prefix_pencil tri origin top large' near short).1
  have rankD := D.finrank_range_add_finrank_ker
  have kerD : finrank K D.ker = g := (P.first_deficient_prefix_kernel tri origin top large' near short).2
  have chart : finrank K ((I → K) ⧸ W) = Fintype.card κ :=
    L.finrank_eq.trans (finrank_fintype_fun_eq_card _)
  rw [LinearMap.range_eq_top.mpr ontoD,finrank_top,chart,kerD,finrank_fintype_fun_eq_card] at rankD
  have valid : c ≤ d+1 := le_trans (by dsimp [c]; rw [Nat.mul_assoc]; omega) near
  have cardI : Fintype.card I + g*g - 1 = 2*g*g+5*g-2 := by
    change Fintype.card (PhysicalPrefix (d+1) c) + g*g - 1 = _
    rw [physical_prefix_card valid]
    dsimp only [c]
    rw [Nat.mul_assoc]
    omega
  refine ⟨_,V,M',rows,pos,fullV,unitM,apartV,pivot,regU,regM,newPencil,newTransfer,⟨chain,chainRange,proj⟩,?_⟩
  intro u j ne
  let τ := algebraMap K (RatFunc K)
  let σ := (parameterShift (t:K)).toRingHom
  have const : σ ∘ (τ ∘ u) = τ ∘ u :=
    funext fun i => (parameterShift (t:K)).commutes (u i)
  have align : ((τ ∘ u) ᵥ* chain.submatrix (fun i => (Fin.last t,i)) id) j =
      parameterShift (t:K) (((τ ∘ u) ᵥ* V) j) := by
    rw [proj]
    exact ((RingHom.map_vecMul σ V (τ ∘ u) j).trans (congrArg
      (fun w => (w ᵥ* V.map σ) j) const)).symm
  have neShift : ((τ ∘ u) ᵥ* chain.submatrix (fun i => (Fin.last t,i)) id) j ≠ 0 := by
    rw [align]
    simpa only [map_zero] using (parameterShift (t:K)).injective.ne ne
  have bound := shiftedChain_final_basis_intDegree_lower X Y Z G ontoX ontoG chain
    (rows.trans (physicalPrefixInclusion hbc)) ident chainRange rankD
    (Nat.sub_le g (finrank K H)) (by simpa only [Fintype.card_fin] using pos) u j neShift
  rwa [cardI,align,parameterShift_intDegree] at bound

theorem ResidualBand.first_deficient_regular_transfer_with_terminal_degree_and_final_basis
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0 = 0)
    (origin : ∀ w∈P.W, w 0 = 0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (large : 3≤g) (near : 2*g*g+5*g ≤ d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
      IsCompl G.ker H →
      let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
      let B := (L.toLinearMap.comp D).toMatrix'
      let C := (L.toLinearMap.comp T).toMatrix'
      let b := g*g+3*g
      let hbc : b ≤ c := by dsimp [b,c]; omega
      let t := g-finrank K H
      let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
        (L.toLinearMap.comp T) (L.toLinearMap.comp D) G
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (M : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) b),
        0 < r ∧ Function.Injective U.mulVecLin ∧ IsUnit M ∧
        Disjoint ((rationalRead B).ker ⊓ (rationalRead C).ker) (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hbc)) id = 1 ∧
        (∀ i : PhysicalPrefix (d+1) b, ∀ j, (U ((physicalPrefixInclusion hbc) i) j).intDegree ≤ 0) ∧
        (∀ i j, (M i j).intDegree ≤ 0) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel C B 0) ∧
        ((Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift (1:K))) * M =
          (C.map (algebraMap K (RatFunc K))) * U) ∧
        (∃ chain : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          LinearMap.range chain.mulVecLin = (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker ∧
          chain.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K))) ∧
        ∀ (u : I → K) (j : Fin r), ((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j ≠ 0 →
          -(↑(2*g*g+5*g-2) : ℤ) ≤ (((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j).intDegree := by
  intro T₀ C₀ e c I W D T H short split
  exact P.first_deficient_regular_transfer_with_terminal_degree_and_final_basis_of_rational_kernel
    origin top tri (by omega) near G ontoG L short split
    (P.first_deficient_rational_kernel anchor origin units top tri large near G ontoG L short split)

/-- Normalize the actual first-deficient terminal transfer through
the literal earlier pivots. Each nonzero constant row combination
has growth at least minus the paid denominator degree m−1. The
entire guarded final-state projection is used to lift this basis;
no arbitrary moving subspace is substituted for the full kernel. -/
theorem ResidualBand.first_deficient_regular_transfer_with_terminal_degree
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0 = 0)
    (origin : ∀ w∈P.W, w 0 = 0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (large : 3≤g) (near : 2*g*g+5*g ≤ d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
      IsCompl G.ker H →
      let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
      let B := (L.toLinearMap.comp D).toMatrix'
      let C := (L.toLinearMap.comp T).toMatrix'
      let b := g*g+3*g
      let hbc : b ≤ c := by dsimp [b,c]; omega
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (M : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) b),
        0 < r ∧ Function.Injective U.mulVecLin ∧ IsUnit M ∧
        Disjoint ((rationalRead B).ker ⊓ (rationalRead C).ker) (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hbc)) id = 1 ∧
        (∀ i : PhysicalPrefix (d+1) b, ∀ j, (U ((physicalPrefixInclusion hbc) i) j).intDegree ≤ 0) ∧
        (∀ i j, (M i j).intDegree ≤ 0) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel C B 0) ∧
        ((Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift (1:K))) * M =
          (C.map (algebraMap K (RatFunc K))) * U) ∧
        ∀ (u : I → K) (j : Fin r), ((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j ≠ 0 →
          -(↑(2*g*g+5*g-2) : ℤ) ≤ (((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j).intDegree := by
  intro T₀ C₀ e c I W D T H short split Q B C b hbc
  obtain ⟨r,U,M,rows,pos,full,unit,apart,piv,regU,regM,pen,tr,_,bound⟩ :=
    P.first_deficient_regular_transfer_with_terminal_degree_and_final_basis anchor origin units top
      tri large near G ontoG L short split
  exact ⟨r,U,M,rows,pos,full,unit,apart,piv,regU,regM,pen,tr,bound⟩

end RKResearch.Certified.Graded.Chronological
