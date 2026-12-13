module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearGradeRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortSignedScale
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact signed consumer of the graded A and Z rows.
The common outside grade is D^(8+6+6), independent of
any slot weight or coefficient computation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (readSuffix)

variable {R : Type*} [CommRing R]

def quadraticI3ExactGradedPowers (d v : R) : Fin 6→R :=
  ![d*v,d^2*v^2,d^3*v^3,d^4*v^4,d^5*v^5,d^6*v^6]

theorem quadratic_I3_exact_graded_powers (d v : R) :
    QuadraticSharedPowerFit d v (quadraticI3ExactGradedPowers d v) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def quadraticI3GradedSignedShort (g d : R) (a : Fin 3→R) (deck : Fin 6→Pair R) (n S : Fin 3→R) (p : Fin 6→R) : R :=
  quadraticI3SignedShort (quadraticI3GradedShortA g d a deck n S p)
    (quadraticI3GradedShortZ g d deck S p) (quadraticI3ShortWedge deck n)

theorem quadratic_I3_graded_signed_short (g d v : R) (a : Fin 3→R) (deck : Fin 6→Pair R) (n S : Fin 3→R)
    (p : Fin 6→R) (fit : QuadraticSharedPowerFit d v p)
    (suffix : ∀ (F : ℕ→R) (j : ℕ),readSuffix g deck F j=quadraticI3SuffixHead S F j) :
    quadraticI3GradedSignedShort g d a deck n S p=d^20*quadraticI3Short g v a deck n := by
  have A (i : Fin 3) := (quadratic_I3_graded_short_row_read g d v a deck n S p fit suffix i).1
  have Z (i : Fin 3) := (quadratic_I3_graded_short_row_read g d v a deck n S p fit suffix i).2
  rw [quadratic_I3_short_signed]
  simp only [quadraticI3GradedSignedShort,quadraticI3SignedShort,A,Z]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
