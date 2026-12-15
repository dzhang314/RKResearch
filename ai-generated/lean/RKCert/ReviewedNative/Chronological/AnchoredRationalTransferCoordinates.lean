module

public import RKCert.ReviewedNative.Chronological.AnchoredRationalTransfer
public import RKCert.ReviewedNative.Chronological.RationalTransferCoordinates

public section

/-! # Matrix coordinates of the actual first-deficient transfer -/

namespace RKResearch.Certified.Graded.Chronological

/-- Express the actual first-deficient moving plane and its shifted
transfer as a positive-width rational matrix basis U and an
invertible matrix G. The basis range stays disjoint from the dead
space and the shifted basis is the entrywise translate of U. -/
theorem ResidualBand.first_deficient_rational_matrix_transfer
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
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (M : Matrix (Fin r) (Fin r) (RatFunc K)),
        0 < r ∧ Function.Injective U.mulVecLin ∧ IsUnit M ∧
        Disjoint ((rationalRead B).ker ⊓ (rationalRead C).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel C B 0) ∧
        (Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift (1:K))) * M =
          (C.map (algebraMap K (RatFunc K))) * U := by
  intro T₀ C₀ e c I W D T H short split Q B C
  obtain ⟨R,nz,leR,apart,E,hE⟩ :=
    P.first_deficient_invertible_rational_transfer anchor origin units top tri large near G ontoG L short split
  obtain ⟨pos,U,M,inj,range,unit,pencil,transfer⟩ :=
    rationalPencil_transfer_coordinates Q C B 1 R nz leR E hE
  refine ⟨_,U,M,pos,inj,unit,?_,pencil,transfer⟩
  rwa [range]

end RKResearch.Certified.Graded.Chronological
