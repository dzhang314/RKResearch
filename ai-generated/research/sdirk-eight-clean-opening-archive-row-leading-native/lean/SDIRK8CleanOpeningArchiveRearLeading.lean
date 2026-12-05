module

public import RKCert.ReviewedNative.PolynomialFixedCapRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveBrackets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.PolynomialCapRead
open Polynomial

variable {R : Type*} [CommRing R]

theorem nat_read (n : ℕ) : AtCap (n:R[X]) 0 (n:R) := by
  simpa only [C_eq_natCast] using constant (n:R)

theorem reindex {p : R[X]} {d e : ℕ} {a b : R} (h : AtCap p d a)
    (hd : d=e) (ha : a=b) : AtCap p e b := by
  subst e
  subst b
  exact h

end RKResearch.Certified.PolynomialCapRead

/-! The actual signed rear scalar head has caps 2,3,3
for beta, feed, and each signed coefficient. Transfer its
literal homogeneous brackets to the prescribed top reads
without assuming that those reads are nonzero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

private theorem scalarX (n : ℕ) : AtCap ((n:R[X])*X) 1 (n:R) :=
  reindex (mul (nat_read n) X_read) rfl (mul_one _)

theorem archive_beta_top : AtCap (archiveBeta (X:R[X])) 2 (-1:R) := by
  have l := add (widen (one (R:=R)) (by decide : 0<1)) (scalarX 2)
  exact reindex (sub (widen l (by decide : 1<2)) (pow X_read 2)) rfl (by ring)

theorem archive_feed_top : AtCap (archiveFeed (X:R[X])) 3 (-1:R) := by
  have m : AtCap (2-X:R[X]) 1 (-1:R) :=
    reindex (sub (widen (nat_read 2) (by decide : 0<1)) X_read) rfl (by ring)
  exact reindex
    (sub (widen (scalarX 4) (by decide : 1<3)) (mul archive_beta_top m)) rfl (by ring)

def leadingArchiveSignedCoefficients : Fin 3→R := ![2,-4,1]

theorem archive_signed_coefficients_top (i : Fin 3) :
    AtCap (archiveSignedCoefficients (X:R[X]) i) 3 (leadingArchiveSignedCoefficients (R:=R) i) := by
  have k:=archive_feed_top (R:=R)
  have a : AtCap (3*X-2:R[X]) 1 (3:R) :=
    reindex (sub (scalarX 3) (widen (nat_read 2) (by decide : 0<1))) rfl (by ring)
  have b : AtCap (1+X:R[X]) 1 (1:R) :=
    reindex (add (widen one (by decide : 0<1)) X_read) rfl (by ring)
  have c : AtCap (2+X:R[X]) 1 (1:R) :=
    reindex (add (widen (nat_read 2) (by decide : 0<1)) X_read) rfl (by ring)
  fin_cases i
  · change AtCap _ 3 (2:R)
    exact reindex (sub (widen (mul (mul (nat_read 2) a) b) (by decide : 2<3))
      (mul (nat_read 2) k)) rfl (by ring)
  · change AtCap _ 3 (-4:R)
    exact reindex (add (widen (mul (mul (neg (nat_read 2)) a) c) (by decide : 2<3))
      (mul (nat_read 4) k)) rfl (by ring)
  · change AtCap _ 3 (1:R)
    exact reindex (sub (widen (mul (nat_read 2) a) (by decide : 1<3)) k) rfl (by ring)

def leadingArchiveRearD (q y : R) : R := -10*q+2*y
def leadingArchiveRearT (q y : R) : R := 2*q^2-4*q*y+y^2
def leadingArchiveRearP (q y : R) : R := 12*q^3-36*q^2*y+18*q*y^2-2*y^3

theorem archive_rear_top (q y : R[X]) (Q Y : R) (d : ℕ)
    (hq : AtCap q d Q) (hy : AtCap y d Y) :
    AtCap (archiveRearD X q y) (5+d) (leadingArchiveRearD Q Y) ∧
    AtCap (archiveRearT X q y) (3+2*d) (leadingArchiveRearT Q Y) ∧
    AtCap (archiveRearP X q y) (5+3*d) (leadingArchiveRearP Q Y) := by
  let B:=archiveBeta (X:R[X])
  let k:=archiveFeed (X:R[X])
  let t:=archiveSignedCoefficients (X:R[X])
  have hB : AtCap B 2 (-1:R):=archive_beta_top
  have hk : AtCap k 3 (-1:R):=archive_feed_top
  have t0 : AtCap (t 0) 3 (2:R):=archive_signed_coefficients_top 0
  have t1 : AtCap (t 1) 3 (-4:R):=archive_signed_coefficients_top 1
  have t2 : AtCap (t 2) 3 (1:R):=archive_signed_coefficients_top 2
  have bm : AtCap (B-1) 2 (-1:R) :=
    reindex (sub hB (widen one (by decide : 0<2))) rfl (by ring)
  have bp : AtCap (B+1) 2 (-1:R) :=
    reindex (add hB (widen one (by decide : 0<2))) rfl (by ring)
  have D1 : AtCap (-6*k-3*B*t 1-2*t 2*(B-1)) 5 (-10:R) :=
    reindex (sub (sub (widen (mul (neg (nat_read 6)) hk) (by decide : 3<5))
      (mul (mul (nat_read 3) hB) t1)) (mul (mul (nat_read 2) t2) bm)) rfl (by ring)
  have D2 : AtCap (6*k-2*t 2*(B+1)) 5 (2:R) :=
    reindex (sub (widen (mul (nat_read 6) hk) (by decide : 3<5))
      (mul (mul (nat_read 2) t2) bp)) rfl (by ring)
  have T0 : AtCap (t 0*q^2) (3+2*d) (2*Q^2) := mul t0 (pow hq 2)
  have T1 : AtCap (t 1*q*y) (3+2*d) (-4*Q*Y) :=
    reindex (mul (mul t1 hq) hy) (by omega) rfl
  have T2 : AtCap (t 2*y^2) (3+2*d) (Y^2) :=
    reindex (mul t2 (pow hy 2)) rfl (by ring)
  have P0 : AtCap (-6*B*t 0) 5 (12:R) :=
    reindex (mul (mul (neg (nat_read 6)) hB) t0) rfl (by ring)
  have P1 : AtCap (6*B*(t 0-t 1)) 5 (-36:R) :=
    reindex (mul (mul (nat_read 6) hB) (sub t0 t1)) rfl (by ring)
  have P2 : AtCap (3*B*t 1-6*B*t 2) 5 (18:R) :=
    reindex (sub (mul (mul (nat_read 3) hB) t1) (mul (mul (nat_read 6) hB) t2)) rfl (by ring)
  have P3 : AtCap (2*B*t 2) 5 (-2:R) :=
    reindex (mul (mul (nat_read 2) hB) t2) rfl (by ring)
  have A0 : AtCap (-6*B*t 0*q^3) (5+3*d) (12*Q^3) := mul P0 (pow hq 3)
  have A1 : AtCap (6*B*(t 0-t 1)*q^2*y) (5+3*d) (-36*Q^2*Y) :=
    reindex (mul (mul P1 (pow hq 2)) hy) (by omega) rfl
  have A2 : AtCap ((3*B*t 1-6*B*t 2)*q*y^2) (5+3*d) (18*Q*Y^2) :=
    reindex (mul (mul P2 hq) (pow hy 2)) (by omega) rfl
  have A3 : AtCap (2*B*t 2*y^3) (5+3*d) (-2*Y^3) := mul P3 (pow hy 3)
  exact ⟨add (mul D1 hq) (mul D2 hy),
    reindex (add (add T0 T1) T2) rfl (by unfold leadingArchiveRearT;ring),
    reindex (add (add (add A0 A1) A2) A3) rfl (by unfold leadingArchiveRearP;ring)⟩

def leadingArchiveBE (q y e f : R) : R := 6*q*f-leadingArchiveRearD q y*e
def leadingArchiveZE (q y e f : R) : R := -6*q*leadingArchiveRearT q y*f-leadingArchiveRearP q y*e

theorem archive_bracket_top (q y e f : R[X]) (Q Y E F : R) (d b : ℕ)
    (hq : AtCap q d Q) (hy : AtCap y d Y) (he : AtCap e b E) (hf : AtCap f b F) :
    AtCap (archivedBE X q y e f) (b+5+d) (leadingArchiveBE Q Y E F) ∧
    AtCap (archivedZE X q y e f) (b+5+3*d) (leadingArchiveZE Q Y E F) := by
  obtain ⟨hD,hT,hP⟩:=archive_rear_top q y Q Y d hq hy
  have hB:=archive_beta_top (R:=R)
  have hk:=archive_feed_top (R:=R)
  have a : AtCap (6*archiveBeta X*archiveFeed X*q*f) ((5+d)+b) (6*Q*F) :=
    reindex (mul (mul (mul (mul (nat_read 6) hB) hk) hq) hf) rfl (by ring)
  have z : AtCap (6*archiveBeta X*q*archiveRearT X q y*f)
      ((5+3*d)+b) (-6*Q*leadingArchiveRearT Q Y*F) :=
    reindex (mul (mul (mul (mul (nat_read 6) hB) hq) hT) hf) (by omega) (by ring)
  exact ⟨reindex (sub a (mul hD he)) (by omega) rfl,
    reindex (sub z (mul hP he)) (by omega) rfl⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
