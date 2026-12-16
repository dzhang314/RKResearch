module

public import RKCert.ReviewedNative.Chronological.AnchoredFirstDeficientPaidPairs
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalRowDegree

public section

/-! # The genuine first-deficient grade-eighteen normalized plane -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial
open scoped Matrix

/-- The grade-eighteen first-deficient kernel has the exact same
normalized plane and literal final-state basis as the broader
transfer entrance. The degree charge is sixteen; no scalar
profile or earlier-block shortening is assumed here. -/
theorem ResidualBand.anchored_third_gain_first_deficient_regular_transfer
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η]
    (P : ResidualBand K 17 2) (anchor : P.x 0 = 0)
    (origin : ∀ w∈P.W, w 0 = 0)
    (units : ∀ k : ℕ, 0<k → k≤17 → (k:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (G : (PhysicalPrefix 18 (14) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix 18 (14) → K) ⧸ prefixErrors P.W (14)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := 14
    let I := PhysicalPrefix 18 c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    rowIngress T₀ 0 (e 1+1) (e 2) < 2 →
      IsCompl G.ker H →
      let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
      let B := (L.toLinearMap.comp D).toMatrix'
      let C := (L.toLinearMap.comp T).toMatrix'
      let b := 10
      let hbc : b ≤ c := by dsimp [b,c]; omega
      let t := 2-finrank K H
      let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
        (L.toLinearMap.comp T) (L.toLinearMap.comp D) G
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (M : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix 18 b),
        0 < r ∧ Function.Injective U.mulVecLin ∧ IsUnit M ∧
        Disjoint ((rationalRead B).ker ⊓ (rationalRead C).ker) (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hbc)) id = 1 ∧
        (∀ i : PhysicalPrefix 18 b, ∀ j, (U ((physicalPrefixInclusion hbc) i) j).intDegree ≤ 0) ∧
        (∀ i j, (M i j).intDegree ≤ 0) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel C B 0) ∧
        ((Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift (1:K))) * M =
          (C.map (algebraMap K (RatFunc K))) * U) ∧
        (∃ chain : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          LinearMap.range chain.mulVecLin = (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker ∧
          chain.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K))) ∧
        ∀ (u : I → K) (j : Fin r), ((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j ≠ 0 →
          -(↑(16) : ℤ) ≤ (((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j).intDegree := by
  intro T₀ C₀ e c I W D T H short split
  exact P.first_deficient_regular_transfer_with_terminal_degree_and_final_basis_of_rational_kernel
    origin top tri (by decide) (by decide : 2*2*2+5*2≤17+1) G ontoG L short split
    (P.anchored_third_gain_first_deficient_rational_kernel anchor origin units top tri G ontoG L short split)

end RKResearch.Certified.Graded.Chronological
