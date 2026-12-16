module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedStableTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortTransfer
import Lean.Elab.Tactic.Omega

public section

/-! # The whole guarded chain for two supported short intervals is a line -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 1600000

/-- The actual stable transfer in the two-short allocation has one
column. Its translate is the literal final-state projection of the
whole guarded chain, not just an arbitrarily selected line. -/
theorem ResidualBand.anchored_two_short_scalar_chain_of_width_charge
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
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (U : Matrix I (Fin 1) (RatFunc K)) (G : Matrix (Fin 1) (Fin 1) (RatFunc K)),
        Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin 1) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          let E := (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker
          LinearMap.range V.mulVecLin=E ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K)) ∧
          finrank (RatFunc K) E=1 := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ I W L Q D T H h t
  obtain ⟨J,onto,compl,r,U,G,r₀,inj,unit,apart,pen,trans,V,span,proj⟩ :=
    P.anchored_supported_matrix_transfer_with_final_basis_of_width_charge anchor origin units top tri large
      a₀ ab bp pc last width tight flat₁ flat₂ paid₁ paid₂ (Or.inl (by omega))
  have bound := P.anchored_supported_short_transfer_rank_le_one tri origin top anchor units a₀ ab bp pc
    last (by omega) short₁ L U G inj unit flat₁ flat₂ paid₁ paid₂ pen trans
  rw [Fintype.card_fin] at bound
  have r1 : r=1 := Nat.le_antisymm bound r₀
  subst r
  refine ⟨J,onto,compl,U,G,inj,unit,apart,pen,trans,V,span,proj,?_⟩
  have upper := LinearMap.finrank_range_le V.mulVecLin
  rw [span,finrank_fintype_fun_eq_card,Fintype.card_fin] at upper
  refine Nat.le_antisymm upper (Submodule.one_le_finrank_iff.mpr ?_)
  intro zero
  have v0 : V=0 := by
    apply Matrix.toLin'.injective
    change V.mulVecLin=(0 : Matrix (Fin (t+1) × I) (Fin 1) (RatFunc K)).mulVecLin
    rw [Matrix.mulVecLin_zero]
    exact LinearMap.range_eq_bot.mp (span.trans zero)
  have u0 : U=0 := by
    ext i j
    have left := congrArg (fun M : Matrix I (Fin 1) (RatFunc K) => M i j) proj
    change V (Fin.last t,i) j=parameterShift (t:K) (U i j) at left
    rw [v0,Matrix.zero_apply] at left
    exact (parameterShift (t:K)).injective (left.symm.trans (map_zero _).symm)
  have no : (fun _ : Fin 1 => (1 : RatFunc K)) = 0 := inj (by rw [u0,Matrix.mulVecLin_zero]; rfl)
  exact one_ne_zero (congrFun no 0)

theorem ResidualBand.anchored_two_short_scalar_chain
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
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (U : Matrix I (Fin 1) (RatFunc K)) (G : Matrix (Fin 1) (Fin 1) (RatFunc K)),
        Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin 1) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          let E := (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker
          LinearMap.range V.mulVecLin=E ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K)) ∧
          finrank (RatFunc K) E=1 := by
  exact P.anchored_two_short_scalar_chain_of_width_charge anchor origin units top tri (by omega)
    a₀ ab bp pc last width (Or.inl large) short₁ short₂

end RKResearch.Certified.Graded.Chronological
