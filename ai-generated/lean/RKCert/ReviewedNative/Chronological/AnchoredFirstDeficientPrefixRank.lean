module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixDetection
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixTransferRank
import Lean.Elab.Tactic.Omega

public section

/-! # The actual first-deficient moving basis is full on its normalizing prefix -/

namespace RKResearch.Certified.Graded.Chronological

/-- The actual first-deficient quotient transfer retains full
column rank on the earlier paid normalization prefix. This is the
literal restriction needed for the rational gauge normalization. -/
theorem ResidualBand.first_deficient_transfer_full_on_normalizing_prefix
    {K κ β : Type*} [Field K] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1)
    (J : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix (d+1) (g*g+5*g)) β (RatFunc K))
    (G : Matrix β β (RatFunc K))
    (full : Function.Injective U.mulVecLin) (unit : IsUnit G) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
    let Q := (J.toLinearMap.comp (prefixErrors P.W (g*g+5*g)).mkQ).toMatrix'
    let D := (J.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W (g*g+5*g))).toMatrix'
    let T := (J.toLinearMap.comp (prefixClock P.x P.W (g*g+5*g))).toMatrix'
    (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) →
    (Q.map (algebraMap K (RatFunc K)))*(U.map (parameterShift (1:K)))*G =
      (T.map (algebraMap K (RatFunc K)))*U →
    Function.Injective
      (U.submatrix (physicalPrefixInclusion (b := g*g+3*g) (c := g*g+5*g) (by omega)) id).mulVecLin := by
  intro T₀ C₀ e short Q D T pencil transfer
  have pMat : (T.map (algebraMap K (RatFunc K)))*U =
      (RatFunc.X : RatFunc K) • ((D.map (algebraMap K (RatFunc K)))*U) := by
    ext i j
    have h := congrFun ((mem_rationalPencilKernel T D 0 _).mp (pencil j)) i
    simp only [map_zero,add_zero,Pi.smul_apply] at h
    exact h
  have valid : g*g+5*g ≤ d+1 := le_trans (by rw [Nat.mul_assoc]; omega) near
  have detect (i : ℕ) (hi : g*g+3*g ≤ i) (_ : i ≤ g*g+5*g) :
      Disjoint (prefixPrimitive P.primitiveMatrix P.W i).ker (prefixErrors P.W i) :=
    P.first_deficient_prefix_primitive_detects_errors tri origin top large near hi short
  exact physicalPrefix_transfer_rank_retained P.primitiveMatrix tri P.x P.W
    (by omega) (by omega) valid detect J U G full unit pMat transfer

end RKResearch.Certified.Graded.Chronological
