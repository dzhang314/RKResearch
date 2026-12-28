module

public import RKCert.ReviewedNative.Chronological.SquareCircuitCompleteIVT
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial
open scoped Polynomial
noncomputable section

theorem real_polynomialIVT : PolynomialIVT ℝ := polynomialIVT_of_complete

/-- The concrete real local circuit, with distinct nonzero sites and
the sharpened dimension inequality. -/
theorem exists_real_square_circuit (N w d : ℕ)
    (hw : 0<w) (hd : 2≤d) (heven : 2∣d) (budget : N+w+d≤d*d+2) :
    let I := Coord (w+2*d-1) d
    ∃ clock : I→ℝ, Function.Injective clock ∧ (∀ i,clock i≠0) ∧
      ∃ B : Matrix I I ℝ, (∀ i j, i≤j→B i j=0) ∧
        ∃ E : ℝ[X] →ₗ[ℝ] (I→ℝ), ∃ D : (I→ℝ) →ₗ[ℝ] ℝ[X],
          ∀ G : ℝ[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
            D (matrixWord (Matrix.diagonal clock) B bs (E G)) =
              modelWord primitive (fun P=>X*P) bs G :=
  exists_square_circuit_complete N w d hw hd heven budget

end
end RKResearch.Certified.Graded.SquareCircuit
