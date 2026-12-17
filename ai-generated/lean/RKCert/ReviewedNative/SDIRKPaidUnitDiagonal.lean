module

public import RKCert.ReviewedNative.PaidDiagonalParameter
public import RKCert.ReviewedNative.SDIRKPaidRingOneSpareLeading

@[expose] public section

/-! # The exact one-spare strict SDIRK upper at a prescribed unit diagonal -/

namespace RKResearch.Certified.SDIRKRetainedDecoder

open PaidDiagonalParameter TwoDonorDense PaidLocalizedNewtonTail

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Realize the same exact one-spare stage allowance with the requested
unit on every physical diagonal. The weighted train lives over one
localization of ℤ[X]; the final noninjective base change preserves both
the literal diagonal and the cleared next-bush defect. -/
theorem exists_paidExactUnitDiagonalOneSpareSum {N eps : ℕ}
    (parity : eps≤1) (large : 5≤N) (paid : IsUnit ((2*N+eps).factorial : R))
    (γ : R) (unit : IsUnit γ) :
    ∃ s : ℕ, s≤oneSpareRefinedWidth N eps ∧
      ∃ T : ExactTableauAt R γ (2*N+eps) s, scalarMoment T.b (clocks T.A) (2*N+eps)=0 ∧
        ∃ head : Fin (2*N+eps+1) ↪ Fin s, ∀ i, clocks T.A (head i)=(i.val : R) := by
  let p := 2*N+eps
  let map := toPaid paid unit
  obtain ⟨s,bound,T,next,head,clock⟩ := exists_paidExactOneSpareSumAt
    (fieldMap p) (fieldMap_injective p) (diagonal p) (unitDiagonal p)
    (paidFactorial p) (SDIRKHeadGrid.ordinary (paidFactorial p))
    map (toPaid_diagonal paid unit) parity large
  refine ⟨s,bound,T,next,head,fun i => (clock i).trans ?_⟩
  change map (i.val : Universal p) = _
  simp only [map_natCast]

/-- The native all-order explicit upper for a prescribed unit diagonal.
With N=⌊p/2⌋ its integer inequality has the same one-sided asymptotic
coefficient as the diagonal-one constructor. -/
theorem exists_paidExactUnitDiagonalOneSpare {p : ℕ} (positive : 0<p)
    (paid : IsUnit (p.factorial : R)) (γ : R) (unit : IsUnit γ) :
    let N := p/2
    ∃ s : ℕ, Nonempty (ExactTableauAt R γ p s) ∧
      24*s≤3*p*p+32*N*(Nat.sqrt N+1)+264*p :=
  exists_paidExactOneSpareBoundAt positive paid (fun parity large pay => by
    obtain ⟨s,budget,T,_⟩ := exists_paidExactUnitDiagonalOneSpareSum parity large pay γ unit
    exact ⟨s,⟨T⟩,budget⟩)

end RKResearch.Certified.SDIRKRetainedDecoder
