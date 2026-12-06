module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveInfinityMixedRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralCenters

@[expose] public section

/-! The literal signed-radix coefficient slices are exactly the
low reciprocal-diagonal coefficients of the original centered
clock. Compare the existing finite list readers, not a dense
expanded bivariate polynomial. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine Polynomial
open RegularClock

/-- Both tensors consist of the same nineteen published integer rows. -/
theorem literal_coefficients_match :
    literalCoefficients=SymmetricSource.coefficients := rfl

private theorem scaled_row_match (d : ℕ) (D : ℤ) (j : ℕ) (t : List ZP) :
    scaledRow d D j t=FrontClock.scaledSliceRow d D j t := by
  induction t generalizing d with
  | nil=>rfl
  | cons p t ih=>simp only [scaledRow,FrontClock.scaledSliceRow,ih]

private theorem scaled_slice_match (d : ℕ) (D : ℤ) (j : ℕ) (t : List (List ZP)) :
    scaledSlice d D j t=FrontClock.scaledSlice d D j t := by
  induction t generalizing d with
  | nil=>rfl
  | cons p t ih=>simp only [scaledSlice,FrontClock.scaledSlice,scaled_row_match,ih]

private theorem horner_match {R : Type*} [CommRing R] (a : R) (t : List R) :
    QuadraticAffine.horner a t=KroneckerSource.horner a t := by
  induction t with
  | nil=>rfl
  | cons p t ih=>simp only [QuadraticAffine.horner,KroneckerSource.horner,ih]

private theorem integer_horner_match {R : Type*} [CommRing R] (a : R) (t : ZP) :
    IntegerPolyRootReplay.eval t a=KroneckerSource.horner a (t.map (fun f : ℤ=>(f:R))) := by
  induction t with
  | nil=>rfl
  | cons p t ih=>simp only [IntegerPolyRootReplay.eval,KroneckerSource.horner,List.map_cons,ih]

private theorem scalar_slice_match {R : Type*} [CommRing R] (a b : R) (t : List ZP) :
    scalarSlice a b t=FrontClock.diagonalSliceValue a b t := by
  unfold scalarSlice FrontClock.diagonalSliceValue
  rw [horner_match]
  apply congrArg (KroneckerSource.horner b)
  apply List.map_congr_left
  intro p _
  exact integer_horner_match a p

/-- A direct slice of the actual centered polynomial equals the
literal reader over the exact quadratic coefficient ring. -/
theorem actual_literal_centered_slice (u : Base) (c D : ℤ) (r : ℕ) (bound : r≤42) :
    (archiveInfinityCenterPoly u c D).coeff r=centeredSlicePolynomial u c D r := by
  rw [archive_infinity_center_slice u c D r bound]
  unfold archiveInfinityCenterSlice centeredSlicePolynomial slicePolynomial literalSlice
  rw [affine_slice_poly,←scalar_slice_match,scaled_slice_match,literal_coefficients_match]; rfl

/-- Only the finite supported slices are needed. In particular
all lower and weighted-boundary reads of the three checked centers
are now reads of the original reciprocal clock. -/
theorem actual_literal_center_coeff (u : Base) (c D : ℤ) (r : ℕ) (bound : r≤42) :
    (archiveInfinityCenterPoly u c D).coeff r=(literalCenterPolynomial u c D).coeff r :=
  (actual_literal_centered_slice u c D r bound).trans (literal_center_coeff u c D r bound).symm

theorem actual_center_mixed_transport {R : Type*} [CommRing R]
    (f : Base→+*R) (u : Base) (c D : ℤ) (r j : ℕ) (bound : r≤42) :
    ((archiveInfinityCenterPoly (f u) c D).coeff r).coeff j=
      f (((literalCenterPolynomial u c D).coeff r).coeff j) := by
  rw [←archive_infinity_mixed_coeff_map f u c D r j,actual_literal_center_coeff u c D r bound]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
