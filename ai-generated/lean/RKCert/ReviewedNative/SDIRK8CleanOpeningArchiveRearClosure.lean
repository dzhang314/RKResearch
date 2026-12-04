module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns

@[expose] public section

/-! Reflection supplies the rear-slot equations used by the
polynomial exterior calculation, with its original row order. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ConstantColumns
open SmallProjectiveCubicCut Polynomial

variable {R : Type*} [CommRing R]

/-- The literal reflected archive reads supply the rear-slot
premise over any commutative ring. -/
theorem archive_rear_slots (g u v : R) : RearSlots g u v :=
  fun w budget j => rear_slot_read g u v w budget j

/-- A common diagonal and two rear guards divide every literal
archive cofactor over the polynomial ring. -/
theorem archive_polynomial_cofactor_factor_unconditional (u v : R) (i : Fin 4) :
    archivedRawClockCofactors (X:R[X]) (C u) (C v) i=
      (X^4*rearGuard (C u)*rearGuard (C v))*polynomialQuotient u v i :=
  archive_polynomial_cofactor_factor u v (archive_rear_slots (X:R[X]) (C u) (C v)) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ConstantColumns
