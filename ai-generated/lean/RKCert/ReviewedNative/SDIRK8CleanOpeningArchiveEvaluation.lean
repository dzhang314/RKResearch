module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRearClosure
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The guarded exterior formula is natural under coefficient
maps. Evaluating the polynomial quotient requires no division;
identifying it with the field quotient is a separate step. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ConstantColumns
open SmallProjectiveCubicCut RegularClock NormalizedColumns Polynomial
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R : Type*} [CommRing R]

private theorem archive_exterior_cofactors (g u v : R) :
    archivedRawClockCofactors g u v=
      undo (cut g u) (cut g v)
        (guardCofactors g (rearGuard u) (rearGuard v) (cofactors (normalized g u v))) := by
  have h : archivedRawClockCofactors g u v=cofactors (archiveColumns g u v) := by
    funext i
    fin_cases i <;> rfl
  rw [h,cofactors_shift (cut g u) (cut g v) (archiveColumns g u v),
    archive_normalized_columns g u v (archive_rear_slots g u v),cofactors_guard_columns]

variable {S : Type*} [CommRing S]

private theorem normalized_cofactors_map (f : R→+*S) (g u v : R) (i : Fin 4) :
    f (cofactors (normalized g u v) i)=
      cofactors (normalized (f g) (f u) (f v)) i := by
  have det_map (a b c : Segre.Col R) :
      f (Segre.det a b c)=Segre.det (mapColumn f a) (mapColumn f b) (mapColumn f c) := by
    simp [Segre.det,mapColumn]
  fin_cases i <;> simp [cofactors,det_map,normalized_map]

private theorem guard_cofactors_map (f : R→+*S) (g du dv : R) (q : Fin 4→R) (i : Fin 4) :
    f (guardCofactors g du dv q i)=
      guardCofactors (f g) (f du) (f dv) (fun j=>f (q j)) i := by
  fin_cases i <;> simp [guardCofactors]

private theorem undo_map (f : R→+*S) (u v : R) (q : Fin 4→R) (i : Fin 4) :
    f (undo u v q i)=undo (f u) (f v) (fun j=>f (q j)) i := by
  fin_cases i <;> simp [undo]

/-- Applying a ring homomorphism commutes with the four literal
archive cofactors, without choosing a pivot or a nonzero entry. -/
theorem archive_raw_cofactor_map (f : R→+*S) (g u v : R) (i : Fin 4) :
    f (archivedRawClockCofactors g u v i)=
      archivedRawClockCofactors (f g) (f u) (f v) i := by
  rw [archive_exterior_cofactors g u v,archive_exterior_cofactors (f g) (f u) (f v)]
  simp only [undo_map,guard_cofactors_map,normalized_cofactors_map,cut,rearGuard,
    map_mul,map_pow,map_sub,map_ofNat,map_one]

/-- Evaluate the common factor and its division-free witness
while mapping the base coefficients into any commutative ring. -/
theorem archive_eval_cofactor_factor (f : R→+*S) (g : S) (u v : R) (i : Fin 4) :
    archivedRawClockCofactors g (f u) (f v) i=
      (g^4*rearGuard (f u)*rearGuard (f v))*eval₂ f g (polynomialQuotient u v i) := by
  let F : R[X]→+*S := eval₂RingHom f g
  have hX : F X=g := by simp [F]
  have hC (t : R) : F (C t)=f t := by simp [F]
  have hD (t : R) : F (rearGuard (C t))=rearGuard (f t) := by
    simp only [rearGuard,map_mul,map_pow,map_sub,map_one,map_ofNat,hC]
  have h:=congrArg F (archive_polynomial_cofactor_factor_unconditional u v i)
  simp only [archive_raw_cofactor_map,map_mul,map_pow,hX,hC,hD] at h
  simpa only [F,coe_eval₂RingHom] using h

variable {K : Type*} [Field K]

/-- Only this comparison to the field-normalized archive
cofactor needs the original guard to be nonzero. -/
theorem archive_primitive_eq_eval (f : R→+*K) (g : K) (u v : R)
    (guard : ratioGuard g (f u) (f v)≠0) (i : Fin 4) :
    archivePrimitiveCofactors g (f u) (f v) i=eval₂ f g (polynomialQuotient u v i) := by
  have h : g^4*rearGuard (f u)*rearGuard (f v)=ratioGuard g (f u) (f v) := by
    simp only [rearGuard,ratioGuard,mul_assoc]
  change (ratioGuard g (f u) (f v))⁻¹*archivedRawClockCofactors g (f u) (f v) i=_
  rw [archive_eval_cofactor_factor f g u v i,h,←mul_assoc,inv_mul_cancel₀ guard,one_mul]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ConstantColumns
