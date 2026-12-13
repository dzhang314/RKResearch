module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortDeck
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0BranchAssembly
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetRead
import Mathlib.Algebra.Divisibility.Basic

@[expose] public section

/-! The exact W=0 incidence target after the fourteen paid
powers. The short comparison is still a hypothesis. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

theorem quadratic_I3_thirty_of_short {K : Type*} [CommRing K] (u v : K[X]) (q : Fin 4→K[X])
    (h1 : (q 1).coeff 0=0) (h2 : (q 2).coeff 0=0)
    (fit : (X:K[X])^16∣quadraticI3ShortPolynomial u v q) :
    (X:K[X])^30∣archivePrimitiveI3 (X:K[X]) u v q := by
  have hpow : (X:K[X])^30=(X:K[X])^14*(X:K[X])^16 := pow_add (X:K[X]) 14 16
  rw [quadratic_I3_short_polynomial_factor u v q h1 h2,hpow]
  exact mul_dvd_mul_left ((X:K[X])^14)
    (dvd_mul_of_dvd_right fit (q 0*(archiveBeta v)^2*(2+4*u)^2))

private theorem i3_zero_coeff_of_exact_shift {K : Type*} [Field K]
    (L : K) (hL : L≠0) (tape q : K[X])
    (read : (X:K[X])*tape=C L*q) :
    q.coeff 0=0 := by
  have h := congrArg (fun p : K[X]=>p.coeff 0) read
  rw [coeff_X_mul_zero,coeff_C_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hL

theorem actual_quadratic_W0_short_input_zeros {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (q 1).coeff 0=0 ∧ (q 2).coeff 0=0 := by
  have hL : (quadraticW0R2SmallDen:K)≠0 := Nat.cast_ne_zero.mpr (by simp [quadraticW0R2SmallDen])
  exact ⟨i3_zero_coeff_of_exact_shift (quadraticW0R2SmallDen:K) hL _ _
      (quadratic_w0_r1_small_exact_read a b ha hb),
    i3_zero_coeff_of_exact_shift (quadraticW0R2SmallDen:K) hL _ _
      (quadratic_w0_r2_small_exact_read a b ha hb)⟩

theorem actual_quadratic_I3_W0_of_short_incidence {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (short : let u:=C (1+a)
      let v:=quadraticJetCentre b (quadraticLiteralJet a b)
      let q:=quadraticW0StrippedPolynomial a b ha hb
      (X:K[X])^16∣quadraticI3ShortPolynomial u v q) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  have h:=actual_quadratic_W0_short_input_zeros a b ha hb
  exact actual_quadratic_I3_W0_of_incidence a b ha hb
    (quadratic_I3_thirty_of_short _ _ _ h.1 h.2 short)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
