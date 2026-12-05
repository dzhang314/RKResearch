module

public import RKCert.ReviewedNative.AffineCoefficientList
public import RKCert.ReviewedNative.SDIRK8ClockHomogeneousTensor
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual reciprocal clock after a centered opening change
Y=D*V-c. X is the outer reciprocal-diagonal variable; Y is the
indeterminate of its coefficient ring. Read one X slice with
ascending Y coefficient lists, not a dense symbolic expansion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial IntegerPolyRootReplay RegularClock RegularClock.KroneckerSource
open RKResearch.Certified.AffineCoefficientList

variable {R S : Type*} [CommRing R] [CommRing S]

def affineSliceCoeffs (a0 a1 b0 b1 : R) (t : List ZP) : List R :=
  affineHorner b0 b1 (t.map (fun p=>affineHorner a0 a1 (p.map (fun f : ℤ=>[(f:R)]))))

theorem affine_slice_poly (a0 a1 b0 b1 : R) (t : List ZP) :
    polynomial (affineSliceCoeffs a0 a1 b0 b1 t)=
      FrontClock.diagonalSliceValue (affinePolynomial a0 a1) (affinePolynomial b0 b1) t := by
  unfold affineSliceCoeffs FrontClock.diagonalSliceValue
  rw [polynomial_affine_horner]
  apply congrArg (horner (affinePolynomial b0 b1))
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p _
  rw [polynomial_affine_horner]
  apply congrArg (horner (affinePolynomial a0 a1))
  simp only [List.map_map,Function.comp_def,polynomial_singleton]
  exact List.map_congr_left (fun f _=>map_intCast (C : R→+*R[X]) f)

/-- Integral scaling D^18 of the original reciprocal clock, using
the actual sum/product triangle cap 18. No division by D. -/
noncomputable def archiveInfinityCenterPoly (u : R) (c D : ℤ) : (R[X])[X] :=
  tensorValue X
    (C (affinePolynomial ((D:R)*u+(c:R)) 1))
    (C (affinePolynomial (u*(c:R)) u))
    (FrontClock.scaleTriangle 18 D (FrontClock.reverseTensorCoeffs 42 SymmetricSource.coefficients))

def archiveInfinityCenterSlice (u : R) (c D : ℤ) (r : ℕ) : List R :=
  affineSliceCoeffs ((D:R)*u+(c:R)) 1 (u*(c:R)) u
    (FrontClock.scaledSlice 18 D (42-r) SymmetricSource.coefficients)

theorem archive_infinity_center_slice (u : R) (c D : ℤ) (r : ℕ) (bound : r≤42) :
    (archiveInfinityCenterPoly u c D).coeff r=polynomial (archiveInfinityCenterSlice u c D r) := by
  unfold archiveInfinityCenterPoly archiveInfinityCenterSlice
  rw [FrontClock.tensor_diagonal_coeff,FrontClock.scale_reverse_tensor_diagonal_read _ _ _ _ _ _ _ bound]
  exact (affine_slice_poly _ _ _ _ _).symm

theorem archive_infinity_mixed_coeff (u : R) (c D : ℤ) (r j : ℕ) (bound : r≤42) :
    ((archiveInfinityCenterPoly u c D).coeff r).coeff j=
      (archiveInfinityCenterSlice u c D r).getD j 0 := by
  rw [archive_infinity_center_slice u c D r bound,polynomial_coeff]

/-- Evaluate the actual centered polynomial at X=x and Y=D V-c.
The scale is retained even when D is not a unit. -/
theorem archive_infinity_center_eval (x u v : R) (c D : ℤ) :
    ((archiveInfinityCenterPoly u c D).eval (C x)).eval ((D:R)*v-(c:R))=
      (D:R)^18*(archiveInfinityS x u).eval v := by
  let F : (R[X])[X]→+*R :=
    (evalRingHom ((D:R)*v-(c:R))).comp (evalRingHom (C x))
  have hx : F (X:(R[X])[X])=x := by simp [F]
  have ha : F (C (affinePolynomial ((D:R)*u+(c:R)) 1))=(D:R)*(u+v) := by
    simp [F,affinePolynomial]; ring
  have hb : F (C (affinePolynomial (u*(c:R)) u))=(D:R)*(u*v) := by
    simp [F,affinePolynomial]; ring
  change F (archiveInfinityCenterPoly u c D)=_
  rw [archiveInfinityCenterPoly,FrontClock.map_tensor F,hx,ha,hb]
  have cap : triangleDegree (FrontClock.reverseTensorCoeffs 42 SymmetricSource.coefficients)≤18 := by
    rw [FrontClock.reverse_tensor_triangle]
    exact coefficients_triangle.le
  rw [FrontClock.scale_triangle_value x (u+v) (u*v) D 18 _ cap]
  rw [←eval₂_id,archive_infinity_S_evaluate]; simp only [RingHom.id_apply]

/-- All mixed coefficients transport through the coefficient ring.
Only the coefficient tables already in the original tensor are used. -/
theorem archive_infinity_center_map (f : R→+*S) (u : R) (c D : ℤ) :
    (archiveInfinityCenterPoly u c D).map (mapRingHom f)=
      archiveInfinityCenterPoly (f u) c D := by
  let F : (R[X])[X]→+*(S[X])[X] := mapRingHom (mapRingHom f)
  have hx : F (X:(R[X])[X])=(X:(S[X])[X]) := by simp [F]
  have ha : F (C (affinePolynomial ((D:R)*u+(c:R)) 1))=
      C (affinePolynomial ((D:S)*f u+(c:S)) 1) := by
    simp [F,affinePolynomial]
  have hb : F (C (affinePolynomial (u*(c:R)) u))=
      C (affinePolynomial (f u*(c:S)) (f u)) := by
    simp [F,affinePolynomial]
  change F (archiveInfinityCenterPoly u c D)=_
  rw [archiveInfinityCenterPoly,FrontClock.map_tensor F,hx,ha,hb]; rfl

theorem archive_infinity_mixed_coeff_map (f : R→+*S) (u : R) (c D : ℤ) (r j : ℕ) :
    f (((archiveInfinityCenterPoly u c D).coeff r).coeff j)=
      ((archiveInfinityCenterPoly (f u) c D).coeff r).coeff j := by
  rw [←Polynomial.coeff_map]
  have inner : ((archiveInfinityCenterPoly u c D).coeff r).map f=
      (archiveInfinityCenterPoly (f u) c D).coeff r := by
    simpa only [Polynomial.coeff_map,Polynomial.coe_mapRingHom] using
      congrArg (fun p : (S[X])[X]=>p.coeff r) (archive_infinity_center_map f u c D)
  rw [inner]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
