module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningForward
import Mathlib.Tactic.Ring

@[expose] public section

/-! Forward homogeneous coefficients in the four-row incidence.
The mid-clock mark is multiplied, not divided by the fifth numerator
or any clock-pair coordinate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening

section Archive
variable {R : Type*} [CommRing R]

def archiveForwardT (a : Fin 3→R) (n q : R) :=
  a 0*q^2+a 1*n*q+a 2*n^2

def archiveForwardP (a : Fin 3→R) (n q : R) :=
  (-6*a 0)*q^3+(6*(a 0-a 1))*n*q^2+(3*a 1-6*a 2)*n^2*q+2*a 2*n^3

def archiveForwardEpsilon (a : Fin 3→R) := 6-2*a 2

def archiveFifthNumerator (a : Fin 3→R) (n q an ad tn td : R) :=
  tn*ad*archiveForwardP a n q-6*td*(n*ad-an*q)*archiveForwardT a n q

end Archive

variable {K : Type*} [Field K] [CharZero K]

theorem archive_forward_homogeneous (a : Fin 3→K) (n q x : K) (clock : n=q*x) :
    archiveForwardT a n q=q^2*quadraticMark a x ∧
    archiveForwardP a n q=6*q^3*integratedStrictMark a x := by
  constructor
  · rw [clock]
    unfold archiveForwardT quadraticMark
    ring
  · rw [clock]
    unfold archiveForwardP integratedStrictMark
    ring

theorem archive_forward_epsilon (u : K) :
    archiveForwardEpsilon (forwardCoefficients u)=6*forwardEpsilon u := by
  unfold archiveForwardEpsilon forwardEpsilon
  ring

/-- If the literal homogeneous clocks have scales q and ad, the archived
fifth numerator contains their product of degrees three and one,
respectively. Neither scale and neither fifth-pair coordinate is
assumed nonzero. -/
theorem archive_fifth_homogeneous (a : Fin 3→K) (n q an ad tn td x A : K)
    (clock : n=q*x) (fourth : an=ad*A) :
    archiveFifthNumerator a n q an ad tn td=
      6*ad*q^3*(tn*integratedStrictMark a x-td*(x-A)*quadraticMark a x) := by
  obtain ⟨T,P⟩:=archive_forward_homogeneous a n q x clock
  unfold archiveFifthNumerator
  rw [T,P,clock,fourth]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
