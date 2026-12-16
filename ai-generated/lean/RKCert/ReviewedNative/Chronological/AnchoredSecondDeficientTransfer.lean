module

public import RKCert.ReviewedNative.Chronological.AnchoredSecondDeficientGeometry
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedStableTransfer
import Lean.Elab.Tactic.Omega

public section

/-! # The actual second-deficient matrix transfer -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial Matrix Reverse

set_option maxHeartbeats 2400000

/-- A full first block and second-deficient interval have the same
guarded invertible transfer, with its exact translated final basis.
Before proving rank one, only the codimension-one terminal subspace
is clock invariant; one leading degree is explicitly charged. -/
theorem ResidualBand.anchored_second_deficient_matrix_transfer_with_final_basis_of_width_charge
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
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K)) := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid quota I W L Q D T H h t
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let Db := prefixPrimitive P.primitiveMatrix P.W c
  let J := PhysicalInterval (d+1) p c
  let B : (J → K) →ₗ[K] (J → K) := (P.primitiveMatrix.submatrix Subtype.val Subtype.val).mulVecLin
  let E := extendColumn (K := K) (physicalIntervalInclusion (n := d+1) (c := c) p₀)
  let S := B.ker.map E
  obtain ⟨_,_,dim,dimS,incl,stay,head,_,_,live,lead⟩ :=
    P.anchored_second_deficient_clock_subspace_of_two anchor origin units top tri large
      a₀ ab bp pc last wide₂ flat₁ flat₂ paid quota
  have dimS' : finrank K S=g-1 := dimS
  have space : g≤finrank K S+1 := by omega
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last) flat₁ paid le_rfl
    (ac.trans last)).2.2
  have detect := P.prefix_primitive_disjoint_of_head_read tri origin ac read
  have hidden (z : I → K) (hz : z∈H) (i : I) (hi : i.val.val<a) : z i=0 :=
    congrFun (head z hz.1) ⟨i.val,i.property.1,hi⟩
  refine P.anchored_matrix_transfer_with_final_basis_of_width_charge anchor origin units top tri large
    a₀ ac last width tight read dim S incl stay space live detect lead hidden ?_
  intro visible G k start bound cover
  exact P.actual_pair_sample_of_full_first anchor origin units top tri a₀ ab bc last wide₁
    visible G L.toLinearMap start bound cover flat₁ paid

theorem ResidualBand.anchored_second_deficient_matrix_transfer_with_final_basis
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
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K)) := by
  exact P.anchored_second_deficient_matrix_transfer_with_final_basis_of_width_charge anchor origin units top tri (by omega)
    a₀ ab bp pc last width (Or.inl large) wide₁ wide₂

end RKResearch.Certified.Graded.Chronological
