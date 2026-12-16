module

public import RKCert.ReviewedNative.Chronological.AnchoredRationalTransferCoordinates
public import RKCert.ReviewedNative.Chronological.AnchoredFirstDeficientPrefixRank
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixTransferGauge
import Lean.Elab.Tactic.Omega

public section

/-! # The actual gauge normalized through the first-deficient head -/

namespace RKResearch.Certified.Graded.Chronological

/-- The actual first-deficient moving plane has a regular terminal
transfer after normalization on its earlier paid prefix. The
selected pivot rows lie in that physical prefix and remain the
literal identity inside the same terminal basis. -/
theorem ResidualBand.first_deficient_regular_matrix_transfer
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
        (Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift (1:K))) * M =
          (C.map (algebraMap K (RatFunc K))) * U := by
  intro T₀ C₀ e c I W D T H short split Q B C b hbc
  obtain ⟨r,U,M,pos,inj,unit,apart,pencil,transfer⟩ :=
    P.first_deficient_rational_matrix_transfer anchor origin units top tri large near G ontoG L short split
  have large' : 2 ≤ g := Nat.le_trans (by decide : 2 ≤ 3) large
  have headFull := P.first_deficient_transfer_full_on_normalizing_prefix
    tri origin top large' near L U M inj unit short pencil transfer
  have detect : Disjoint (prefixPrimitive P.primitiveMatrix P.W b).ker (prefixErrors P.W b) :=
    P.first_deficient_prefix_primitive_detects_errors tri origin top large' near le_rfl short
  obtain ⟨rows,A,uA,uM,range,pivot,regU,regM,pencilA,transferA⟩ :=
    physicalPrefix_transfer_regular_gauge P.primitiveMatrix tri P.x P.W hbc detect L
      1 U M headFull unit pencil transfer
  have fullA : Function.Injective (U*A).mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact inj.comp (Matrix.mulVec_injective_iff_isUnit.mpr uA)
  refine ⟨r,U*A,rationalTransferGauge 1 M A,rows,pos,fullA,uM,?_,pivot,regU,regM,pencilA,transferA⟩
  rwa [range]

end RKResearch.Certified.Graded.Chronological
