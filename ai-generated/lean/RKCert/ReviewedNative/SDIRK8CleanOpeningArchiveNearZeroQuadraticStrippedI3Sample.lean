module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticQ012Order
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3SampleFit
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The actual quadratic incidence can be checked after peeling
the common t from its three primitive cofactors. Stock I3 carries
sixteen copies of this factor. Hence 33 normalized cofactor slots
and 30 ordinary incidence slots suffice for an exact t^46 sample. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (cut rearGuard)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open RKResearch.Certified.PolynomialFourColumnGuard

theorem archive_I3_primitive_scale_sixteen {R : Type*} [CommRing R] (g u v h : R) (q : Fin 4→R) :
    archivePrimitiveI3 g u v (fun i=>h*q i)=h^16*archivePrimitiveI3 g u v q := by
  have zeroPair : archiveScalePair h (⟨0,0⟩:Pair R)=⟨0,0⟩ := by simp [archiveScalePair]
  have power : archiveMinorGuardPower (Fin.last 3)=16 := rfl
  have e := archive_parameter_guard_minor g v h (archiveCleanForwardNumerator u) (2+4*u)
    (archiveCofactorDeck g u v q) ⟨0,0⟩ (Fin.last 3)
  unfold archivePrimitiveI3
  rw [archive_cofactor_deck_scale]
  simpa only [zeroPair,power,Fin.succAbove_last_apply] using e

variable {K : Type*} [Field K]

/-- Each normalized input is a concrete stock residual; q is a
candidate for the *stripped* primitive polynomial (actual q/t).
No fourth cofactor, numerical division by a guard, or recomputed
raw tensor is a premise. -/
theorem actual_quadratic_I3_sample_of_stripped_packet (u v : K[X]) (q : Fin 4→K[X])
    (cutoff : ℕ) (live : rearGuard u*rearGuard v≠0)
    (normalizedFit : ∀ i : Fin 3,(X:K[X])^(3+cutoff)∣
      undo (cut X u) (cut X v)
        (residualCofactors X (rearGuard u) (rearGuard v) (cofactors (normalized (X:K[X]) u v))) i.castSucc-
        (X:K[X])^3*q i.castSucc)
    (incidenceFit : (X:K[X])^cutoff∣archivePrimitiveI3 (X:K[X]) u v q) :
    (X:K[X])^(16+cutoff)∣(archiveOppositeI3 (X:K[X]) u).eval v := by
  let p:=archiveSectionCofactors (X:K[X]) u v
  let pDiv : Fin 4→K[X] := fun i=>(p i).divX
  have cubicPower : (X:K[X])^3=(X:K[X])^2*X := by
    simpa only [pow_one] using (pow_add (X:K[X]) 2 1)
  have pFit (i : Fin 3) : (X:K[X])^(1+cutoff)∣p i.castSucc-(X:K[X])*q i.castSucc := by
    have a := normalizedFit i
    have exp : 3+cutoff=2+(1+cutoff) := by omega
    rw [exp,pow_add,←actual_quadratic_cofactors_times_X_sq u v live i,cubicPower,
      mul_assoc ((X:K[X])^2),←mul_sub] at a
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 X_ne_zero)).mp a
  have pFactor (i : Fin 3) : p i.castSucc=(X:K[X])*pDiv i.castSucc := by
    have take : (X:K[X])∣(X:K[X])^(1+cutoff) := by
      simpa only [pow_one] using (pow_dvd_pow (X:K[X]) (Nat.le_add_right 1 cutoff))
    have h : (X:K[X])∣p i.castSucc := by
      simpa only [sub_add_cancel] using
        (dvd_add (dvd_trans take (pFit i)) (dvd_mul_right (X:K[X]) (q i.castSucc)))
    have h0 : (p i.castSucc).coeff 0=0 := X_dvd_iff.mp h
    have read := X_mul_divX_add (p i.castSucc)
    rw [h0,map_zero,add_zero] at read
    exact read.symm
  have dFit (i : Fin 3) : (X:K[X])^cutoff∣pDiv i.castSucc-q i.castSucc := by
    have h := pFit i
    rw [pFactor i,pow_add,pow_one,←mul_sub] at h
    exact (mul_dvd_mul_iff_left X_ne_zero).mp h
  let m := AdjoinRoot.mk ((X:K[X])^cutoff)
  have dEq (i : Fin 3) : m (pDiv i.castSucc)=m (q i.castSucc) :=
    (AdjoinRoot.mk_eq_mk (f:=(X:K[X])^cutoff)).mpr (dFit i)
  have modEq : m (archivePrimitiveI3 (X:K[X]) u v pDiv)=
      m (archivePrimitiveI3 (X:K[X]) u v q) := by
    rw [archivePrimitiveI3_map,archivePrimitiveI3_map]
    exact archive_I3_congr_first_three _ _ _ _ _ (dEq 0) (dEq 1) (dEq 2)
  have pIncidence : (X:K[X])^cutoff∣archivePrimitiveI3 (X:K[X]) u v pDiv :=
    (AdjoinRoot.mk_eq_zero (f:=(X:K[X])^cutoff)).mp
      (modEq.trans ((AdjoinRoot.mk_eq_zero (f:=(X:K[X])^cutoff)).mpr incidenceFit))
  have guard : archiveSectionGuard (X:K[X]) u v≠0 := by
    simpa only [archiveSectionGuard,mul_assoc] using
      (mul_ne_zero (pow_ne_zero 4 (X_ne_zero (R:=K))) live)
  rw [archive_I3_eval_at_polynomial u v guard]
  change (X:K[X])^(16+cutoff)∣archivePrimitiveI3 (X:K[X]) u v p
  rw [archive_I3_congr_first_three _ _ _ p (fun i => X * pDiv i)
    (pFactor 0) (pFactor 1) (pFactor 2),
    archive_I3_primitive_scale_sixteen,pow_add]
  exact mul_dvd_mul_left _ pIncidence

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
