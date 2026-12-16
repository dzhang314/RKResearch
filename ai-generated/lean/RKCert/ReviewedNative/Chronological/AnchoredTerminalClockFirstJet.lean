module

public import RKCert.ReviewedNative.Chronological.AnchoredTerminalLeadingUnit
public import RKCert.ReviewedNative.Chronological.RationalProperClockFirstJet
import Lean.Elab.Tactic.Omega

public section

/-! # The normalized actual terminal clock first-jet equation -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix
open scoped Classical

/-- The normalized actual transfer has the leading and first-jet
clock identities for the same U and M, with no new normalization.
The coefficient M₁ is its actual residue at order X⁻¹. -/
theorem ResidualBand.first_deficient_regular_transfer_with_clock_first_jet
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
        (∀ (u : I → K) (j : Fin r), ((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j ≠ 0 →
          -(↑(2*g*g+5*g-2) : ℤ) ≤ (((algebraMap K (RatFunc K) ∘ u) ᵥ* U) j).intDegree) ∧
        (∀ i, rationalRowShift M (U i) - P.x i.val • U i ∈ regularRationalRows K (Fin r)) ∧
        (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (P.x i.val • U i) -
          ∑ k, P.primitiveMatrix i.val k.val • U k ∈ regularRationalRows K (Fin r)) ∧
        (∀ i, P.x i.val ≠ 0 → ∀ j, (U i j).intDegree ≤ 2) ∧
        (∀ a : Fin r → K, a ≠ 0 →
          ∃ i : I, b ≤ i.val.val ∧ P.x i.val ≠ 0 ∧
            (U.mulVecLin (algebraMap K (RatFunc K) ∘ a) i).intDegree = 2) ∧
        let x := fun i : I => P.x i.val
        let V₂ := properQuadraticLeading x U
        let M₀ := regularTransferLeading M
        Function.Injective V₂.mulVecLin ∧ IsUnit M₀ ∧
        (∀ i j, (V₂*M₀) i j = x i.val * V₂ i j) ∧
        let V₁ := properQuadraticFirstJet x U
        let M₁ := regularTransferFirstJet M
        (∀ i j, ((V₁+(2:K) • V₂)*M₀+V₂*M₁) i j=x i.val*V₁ i j) ∧
        ∀ (ξ : K) (z : Fin r → K), M₀ *ᵥ z=ξ • z →
          ∀ i, x i.val=ξ → (V₂ *ᵥ (M₁ *ᵥ z)) i=-(2*ξ)*(V₂ *ᵥ z) i := by
  classical
  intro T₀ C₀ e c I W D T H short split Q B C b hbc
  obtain ⟨r,U,M,rows,pos,full,isUnitM,apart,piv,regU,regM,pen,trans,lower,shift,prim,cap,grow,
    leading,unitLeading,intertwine⟩ :=
    P.first_deficient_regular_transfer_with_leading_unit anchor origin units top tri large near
      G ontoG L short split
  have jet := proper_quadratic_first_jet (fun i : I => P.x i.val) U M regM shift cap
  exact ⟨r,U,M,rows,pos,full,isUnitM,apart,piv,regU,regM,pen,trans,lower,shift,prim,cap,grow,
    leading,unitLeading,intertwine,jet,proper_clock_first_jet_matching _ _ _ _ _ jet⟩

end RKResearch.Certified.Graded.Chronological
