module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearGradeCoeffs
import Mathlib.Tactic.Ring

@[expose] public section

/-! Keep the D grades independent of the chosen slot
scales. E and O both receive D³ from the terminal; BE
and ZE then receive D⁸ and D⁶. Every grade compares to
the original ordinary short row under its literal suffix. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair readSuffix)

variable {R : Type*} [CommRing R]

def quadraticI3GradedBE (d : R) (p : Fin 6→R) (q y E O : R) : R :=
  let c:=quadraticI3GradedRearQuintic d p
  c 0*O-(c 1*q+c 2*y)*E

def quadraticI3GradedZE (d : R) (p : Fin 6→R) (q y E O : R) : R :=
  let t:=quadraticI3GradedRearCubic d p
  6*(t 0*q^2+t 1*q*y+t 2*y^2)*O-
    ((-6*t 0)*q^3+6*(t 0-t 1)*q^2*y+(3*t 1-6*t 2)*q*y^2+2*t 2*y^3)*E

theorem quadratic_I3_graded_BE_read (d v : R) (p : Fin 6→R) (q y E O : R)
    (fit : QuadraticSharedPowerFit d v p) :
    quadraticI3GradedBE d p q y (d^3*E) (d^3*O)=d^8*archiveDividedBE v q y E O := by
  obtain ⟨h0,h1,h2⟩:=quadratic_I3_graded_quintic_read d v p fit
  simp only [quadraticI3GradedBE,h0,h1,h2,archiveDividedBE,archiveRearD]
  ring

theorem quadratic_I3_graded_ZE_read (d v : R) (p : Fin 6→R) (q y E O : R)
    (fit : QuadraticSharedPowerFit d v p) :
    quadraticI3GradedZE d p q y (d^3*E) (d^3*O)=d^6*archiveDividedZE v q y E O := by
  obtain ⟨h0,h1,h2⟩:=quadratic_I3_graded_cubic_read d v p fit
  simp only [quadraticI3GradedZE,h0,h1,h2,archiveDividedZE,archiveRearT,archiveRearPWithoutBeta]
  ring

private theorem i3_suffix_head_mul (c : R) (S : Fin 3→R) (T : ℕ→R) :
    quadraticI3SuffixHead S (fun j=>c*T j)=(fun j=>c*quadraticI3SuffixHead S T j) := by
  funext j
  simp only [quadraticI3SuffixHead]
  ring

private theorem i3_finish_mul (c : R) (a b : Pair R) (T : ℕ→R) (j : ℕ) :
    quadraticI3FinishOpeningsAt a b (fun k=>c*T k) j=c*quadraticI3FinishOpeningsAt a b T j := by
  simp only [quadraticI3FinishOpeningsAt]
  ring

theorem quadratic_I3_shared_EO_grade (g c : R) (deck : Fin 6→Pair R) (S : Fin 3→R)
    (T : ℕ→R) (i : Fin 3) :
    quadraticI3SharedE deck S (fun j=>c*T j) i=c*quadraticI3SharedE deck S T i ∧
    quadraticI3SharedO g deck S (fun j=>c*T j) i=c*quadraticI3SharedO g deck S T i := by
  have hop : (fun j=>c*T (j+1)-g*(c*T j))=(fun j=>c*(T (j+1)-g*T j)) := by
    funext j
    ring
  constructor
  · simp only [quadraticI3SharedE,i3_suffix_head_mul,i3_finish_mul]
    ring
  · simp only [quadraticI3SharedO,hop,i3_suffix_head_mul,i3_finish_mul]
    ring

def quadraticI3GradedShortA (g d : R) (a : Fin 3→R) (deck : Fin 6→Pair R) (n S : Fin 3→R)
    (p : Fin 6→R) (i : Fin 3) : R :=
  let x:=ordinaryPair deck i
  let T:=quadraticI3GradedTerminalHead g d p
  archiveForwardP a (n i) x.z*quadraticI3GradedBE d p (g*x.z) (x.z-x.x)
    (quadraticI3SharedE deck S T i) (quadraticI3SharedO g deck S T i)

def quadraticI3GradedShortZ (g d : R) (deck : Fin 6→Pair R) (S : Fin 3→R)
    (p : Fin 6→R) (i : Fin 3) : R :=
  let x:=ordinaryPair deck i
  let T:=quadraticI3GradedTerminalHead g d p
  quadraticI3GradedZE d p (g*x.z) (x.z-x.x) (quadraticI3SharedE deck S T i) (quadraticI3SharedO g deck S T i)

theorem quadratic_I3_graded_short_row_read (g d v : R) (a : Fin 3→R) (deck : Fin 6→Pair R) (n S : Fin 3→R)
    (p : Fin 6→R) (fit : QuadraticSharedPowerFit d v p)
    (suffix : ∀ (F : ℕ→R) (j : ℕ),readSuffix g deck F j=quadraticI3SuffixHead S F j)
    (i : Fin 3) :
    quadraticI3GradedShortA g d a deck n S p i=d^8*quadraticI3ShortA g v a deck n i ∧
    quadraticI3GradedShortZ g d deck S p i=d^6*quadraticI3ShortZ g v deck i := by
  let T:=quadraticI3ShortTerminalHead g v
  have ht : quadraticI3GradedTerminalHead g d p=(fun j=>d^3*T j) :=
    funext (quadratic_I3_graded_terminal_read g d v p fit)
  obtain ⟨E,O⟩:=quadratic_I3_shared_EO_grade g (d^3) deck S T i
  obtain ⟨A,Z⟩:=quadratic_I3_ordinary_az_from_six_head_values g v a deck n S T suffix (fun _ _=>rfl) i
  have bscale (q y e o : R) := quadratic_I3_graded_BE_read d v p q y e o fit
  have zscale (q y e o : R) := quadratic_I3_graded_ZE_read d v p q y e o fit
  constructor
  · simp only [quadraticI3GradedShortA,ht,E,O,bscale,A]
    ring
  · simp only [quadraticI3GradedShortZ,ht,E,O,zscale,Z]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
