module

public import RKCert.ReviewedNative.FiniteBranchSeparation
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal omitted-row-three sample only reads q0,q1,q2.
Raw cofactor fits at t^(cut+4) suffice: the exact common t^4
factor is removed before passage to the cut quotient, and a
nonzero trailing guard coefficient is checked in the actual
univariate coefficient field. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0 (rearGuard)
open RKResearch.Certified.FiniteBranchSeparation

theorem archive_I3_congr_first_three {R : Type*} [CommRing R] (t u v : R) (p q : Fin 4→R)
    (h0 : p 0=q 0) (h1 : p 1=q 1) (h2 : p 2=q 2) :
    archivePrimitiveI3 t u v p=archivePrimitiveI3 t u v q := by
  have table (w : List (Option R)) :
      archiveCofactorTable t u v p w=archiveCofactorTable t u v q w := by
    simp only [archiveCofactorTable,h0,h1,h2]
  have middle (side : Bool) :
      archiveCofactorMiddle t u v p side=archiveCofactorMiddle t u v q side := by
    simp only [archiveCofactorMiddle,table]
  have deck : archiveCofactorDeck t u v p=archiveCofactorDeck t u v q := by
    simp only [archiveCofactorDeck,h0,h1,h2,middle]
  simp only [archivePrimitiveI3,deck]

variable {K : Type*} [Field K]

private theorem archive_I3_eval_at_polynomial (u v : K[X])
    (live : archiveSectionGuard (X:K[X]) u v≠0) :
    (archiveOppositeI3 (X:K[X]) u).eval v=
      archivePrimitiveI3 (X:K[X]) u v (archiveSectionCofactors (X:K[X]) u v) := by
  let f:=evalRingHom v
  have e := archivePrimitiveI3_map f (C (X:K[X])) (C u) (X:(K[X])[X])
    (archiveSectionCofactors (C (X:K[X])) (C u) (X:(K[X])[X]))
  have q (i : Fin 4) :
      f (archiveSectionCofactors (C (X:K[X])) (C u) (X:(K[X])[X]) i)=
        archiveSectionCofactors (X:K[X]) u v i := by
    have h : archiveSectionGuard (f (C (X:K[X]))) (f (C u)) (f (X:(K[X])[X]))≠0 := by
      simpa only [f,coe_evalRingHom,eval_C,eval_X] using live
    simpa only [f,coe_evalRingHom,eval_C,eval_X] using
      (archive_section_cofactors_map f (C (X:K[X])) (C u) (X:(K[X])[X]) h i)
  simp only [show f (C (X:K[X]))=(X:K[X]) by simp [f],
    show f (C u)=u by simp [f],show f (X:(K[X])[X])=v by simp [f],q] at e
  exact e

/-- Approximate primitive cofactors are permitted, but only
after the named stock raw equality has been checked at the
four-slot longer precision. -/
theorem actual_primitive_cofactor_of_raw_sample_fit (u v candidate : K[X]) (i : Fin 4) (cut : ℕ)
    (live : (rearGuard u*rearGuard v).coeff 0≠0)
    (raw : (X:K[X])^(4+cut)∣archivedRawClockCofactors (X:K[X]) u v i-
      (X:K[X])^4*(rearGuard u*rearGuard v)*candidate) :
    (X:K[X])^cut∣archiveSectionCofactors (X:K[X]) u v i-candidate := by
  have read : archivedRawClockCofactors (X:K[X]) u v i-
      (X:K[X])^4*(rearGuard u*rearGuard v)*candidate=
      (X:K[X])^4*((rearGuard u*rearGuard v)*(archiveSectionCofactors (X:K[X]) u v i-candidate)) := by
    rw [archive_section_factor,archiveSectionGuard]
    ring
  rw [read,pow_add] at raw
  exact X_pow_dvd_of_trailing_mul _ _ live cut
    ((mul_dvd_mul_iff_left (pow_ne_zero 4 X_ne_zero)).mp raw)

/-- Pay one exact sample of the actual stock I3 with only
three raw cofactor fits, and one incidence fit in the cut. -/
theorem actual_quadratic_I3_sample_of_raw_packet (u v : K[X]) (q : Fin 4→K[X]) (cut : ℕ)
    (live : (rearGuard u*rearGuard v).coeff 0≠0)
    (raw : ∀ i : Fin 3,
      (X:K[X])^(4+cut)∣archivedRawClockCofactors (X:K[X]) u v i.castSucc-
        (X:K[X])^4*(rearGuard u*rearGuard v)*(q i.castSucc))
    (fit : (X:K[X])^cut∣archivePrimitiveI3 (X:K[X]) u v q) :
    (X:K[X])^cut∣(archiveOppositeI3 (X:K[X]) u).eval v := by
  have hguard : rearGuard u*rearGuard v≠0 := by
    intro h
    exact live (by simp only [h,coeff_zero])
  have guard : archiveSectionGuard (X:K[X]) u v≠0 := by
    simpa only [archiveSectionGuard,mul_assoc] using
      (mul_ne_zero (pow_ne_zero 4 (X_ne_zero (R:=K))) hguard)
  rw [archive_I3_eval_at_polynomial u v guard]
  let m := AdjoinRoot.mk ((X:K[X])^cut)
  have qread (i : Fin 3) : m (archiveSectionCofactors (X:K[X]) u v i.castSucc)=m (q i.castSucc) :=
    (AdjoinRoot.mk_eq_mk (f:=(X:K[X])^cut)).mpr
      (actual_primitive_cofactor_of_raw_sample_fit u v _ i.castSucc cut live (raw i))
  have h : m (archivePrimitiveI3 (X:K[X]) u v (archiveSectionCofactors (X:K[X]) u v))=
      m (archivePrimitiveI3 (X:K[X]) u v q) := by
    rw [archivePrimitiveI3_map,archivePrimitiveI3_map]
    exact archive_I3_congr_first_three _ _ _ _ _ (qread 0) (qread 1) (qread 2)
  apply (AdjoinRoot.mk_eq_zero (f:=(X:K[X])^cut)).mp
  change m (archivePrimitiveI3 (X:K[X]) u v (archiveSectionCofactors (X:K[X]) u v))=0
  exact h.trans ((AdjoinRoot.mk_eq_zero (f:=(X:K[X])^cut)).mpr fit)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
