module

public import RKCert.ReviewedNative.DIRK11RealMassGuard

@[expose] public section

/-! Unconditional exact real existence for the thirteen-stage
ordinary DIRK tableau. The pinned contact, all support units, and
the sparse row/column construction are checked in the kernel. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

open RKResearch RKResearch.FiniteRootedTree
open RealInterval.IntegerTrace
open scoped Matrix

theorem exists_literal_deck : Nonempty Deck := by
  obtain ⟨x,n,_,d,a,p,r,m,_,_,_,_⟩ := exists_marked_real_ordinary_source
  exact ⟨⟨x,n,d,MassInterval.literal_mass_live n d,a,p,r,m⟩⟩

/-- There is a real thirteen-stage lower-triangular Runge--Kutta
tableau of order eleven, with a nonzero order-twelve bush defect. -/
theorem exists_real_dirk11_exact :
    ∃ A : Matrix (Fin 13) (Fin 13) ℝ, ∃ b : Fin 13→ℝ,
      A.IsLowerTriangular ∧ HasOrder 11 A b ∧ ¬HasOrder 12 A b := by
  obtain ⟨D⟩ := exists_literal_deck
  exact ⟨literalA D,literalB D,literal_exact D⟩

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.exists_literal_deck
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.exists_real_dirk11_exact
