module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortOrdinarySuffixRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSharedExteriorPowers
import Mathlib.Tactic.Ring

@[expose] public section

/-! The terminal uses the already graded cubic head. BE
reads a quintic linear palette and ZE a cubic one. These
are exact polynomial identities for arbitrary fitted V
powers, not a new numerical power or row calculation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegralWord (mass)
open ArchiveQ0 (a0 a1 a2)

variable {R : Type*} [CommRing R]

def quadraticI3GradedRearCubic (d : R) (p : Fin 6→R) : Fin 3→R :=
  ![quadraticScaledHeadA d (p 1) (p 2),
    quadraticScaledHeadB d (p 0) (p 1) (p 2),
    quadraticScaledHeadHalfC d (p 0) (p 1) (p 2)]

def quadraticI3GradedTerminalHead (g d : R) (p : Fin 6→R) (j : ℕ) : R :=
  let T:=quadraticI3GradedRearCubic d p
  g^2*T 0*(mass (j+1):R)+g*T 1*(mass (j+2):R)+2*T 2*(mass (j+3):R)

def quadraticI3RearQuinticTerms (d : R) (p : Fin 6→R) : Fin 6→R :=
  ![d^5,d^4*p 0,d^3*p 1,d^2*p 2,d*p 3,p 4]

/-- The three slots are 6 beta*feed, and the q and y
coefficients of the signed archiveRearD. -/
def quadraticI3GradedRearQuintic (d : R) (p : Fin 6→R) : Fin 3→R :=
  let T:=quadraticI3RearQuinticTerms d p
  ![-12*T 0-18*T 1+48*T 2+36*T 3-36*T 4+6*T 5,
     12*T 0+14*T 1-54*T 2-28*T 3+42*T 4-10*T 5,
    -4*T 0-6*T 1+16*T 2+16*T 3-12*T 4+2*T 5]

theorem quadratic_I3_graded_cubic_read (d v : R) (p : Fin 6→R)
    (fit : QuadraticSharedPowerFit d v p) :
    quadraticI3GradedRearCubic d p 0=d^3*archiveSignedCoefficients v 0 ∧
    quadraticI3GradedRearCubic d p 1=d^3*archiveSignedCoefficients v 1 ∧
    quadraticI3GradedRearCubic d p 2=d^3*archiveSignedCoefficients v 2 := by
  refine ⟨?_,?_,?_⟩ <;> simp [quadraticI3GradedRearCubic,quadraticScaledHeadA,quadraticScaledHeadB,
    quadraticScaledHeadHalfC,fit.one,fit.two,fit.three,archiveSignedCoefficients,archiveFeed,archiveBeta] <;> ring

theorem quadratic_I3_graded_terminal_read (g d v : R) (p : Fin 6→R)
    (fit : QuadraticSharedPowerFit d v p) (j : ℕ) :
    quadraticI3GradedTerminalHead g d p j=d^3*quadraticI3ShortTerminalHead g v j := by
  simp [quadraticI3GradedTerminalHead,quadraticI3GradedRearCubic,quadraticI3ShortTerminalHead,
    quadraticScaledHeadA,quadraticScaledHeadB,quadraticScaledHeadHalfC,fit.one,fit.two,fit.three,a0,a1,a2] <;> ring

theorem quadratic_I3_graded_quintic_read (d v : R) (p : Fin 6→R)
    (fit : QuadraticSharedPowerFit d v p) :
    let C:=quadraticI3GradedRearQuintic d p
    let t:=archiveSignedCoefficients v
    C 0=d^5*(6*archiveBeta v*archiveFeed v) ∧
    C 1=d^5*(-6*archiveFeed v-3*archiveBeta v*t 1-2*t 2*(archiveBeta v-1)) ∧
    C 2=d^5*(6*archiveFeed v-2*t 2*(archiveBeta v+1)) := by
  refine ⟨?_,?_,?_⟩ <;> simp [quadraticI3GradedRearQuintic,quadraticI3RearQuinticTerms,
    fit.one,fit.two,fit.three,fit.four,fit.five,archiveSignedCoefficients,archiveFeed,archiveBeta] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
