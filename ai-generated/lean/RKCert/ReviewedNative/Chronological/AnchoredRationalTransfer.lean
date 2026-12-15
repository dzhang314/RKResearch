module

public import RKCert.ReviewedNative.Chronological.RationalPencilTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredRationalLiveHead
public import RKCert.ReviewedNative.Chronological.AnchoredRationalNoPredecessor
public import RKCert.ReviewedNative.Chronological.AnchoredGenericPencilRank

public section

/-! # The actual invertible transfer at the first-deficient terminal cut -/

namespace RKResearch.Certified.Graded.Chronological

open Module

private theorem read_ker_after_coordinates {K ι κ U : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [AddCommGroup U] [Module K U]
    (L : U ≃ₗ[K] (κ → K)) (A : (ι → K) →ₗ[K] U) :
    (L.toLinearMap.comp A).toMatrix'.mulVecLin.ker = A.ker := by
  have h : (L.toLinearMap.comp A).toMatrix'.mulVecLin = L.toLinearMap.comp A :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec (L.toLinearMap.comp A) v
  rw [h,LinearMap.ker_comp_of_ker_eq_bot A (LinearMap.ker_eq_bot.mpr L.injective)]

/-- The actual terminal first-deficient prefix admits a nonzero
moving rational plane and an invertible transfer to its shifted
plane. This consumes the live head of the decoded guarded chain,
the paid primitive dimension, and concrete rational no-predecessor. -/
theorem ResidualBand.first_deficient_invertible_rational_transfer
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
      ∃ R : Submodule (RatFunc K) (I → RatFunc K),
        R ≠ ⊥ ∧ R ≤ rationalPencilKernel C B 0 ∧
        Disjoint ((rationalRead B).ker ⊓ (rationalRead C).ker) R ∧
        ∃ E : R ≃ₗ[RatFunc K] R.map (parameterShiftVec I (1:K)),
          ∀ v : R, rationalRead Q (E v) = rationalRead C v := by
  intro T₀ C₀ e c I W D T H short split Q B C
  have large' : 2≤g := Nat.le_trans (by decide : 2≤3) large
  obtain ⟨r,primitive,step,_,live⟩ :=
    P.first_deficient_rational_live_head anchor origin units top tri large near G ontoG L short split
  obtain ⟨no_pred,dead_dim⟩ :=
    P.first_deficient_rational_no_predecessor tri origin top large' near L 0 short
  have dim := P.first_deficient_rational_pencil_finrank tri origin top large' near L short
  have kdim := (P.first_deficient_prefix_kernel tri origin top large' near short).2
  change finrank K D.ker = g at kdim
  have hk : finrank K H ≤ g :=
    (Submodule.finrank_mono (inf_le_left : H ≤ D.ker)).trans_eq kdim
  have vis : Disjoint B.mulVecLin.ker Q.mulVecLin.ker := by
    change Disjoint (L.toLinearMap.comp D).toMatrix'.mulVecLin.ker
      (L.toLinearMap.comp W.mkQ).toMatrix'.mulVecLin.ker
    rw [read_ker_after_coordinates,read_ker_after_coordinates,Submodule.ker_mkQ]
    exact (P.first_deficient_prefix_pencil tri origin top large' near short).2.1
  apply rationalPencil_invertible_transfer_of_live_chain Q C B r primitive step live _ vis no_pred
  rw [dead_dim,Nat.add_sub_of_le hk]
  exact dim

end RKResearch.Certified.Graded.Chronological
