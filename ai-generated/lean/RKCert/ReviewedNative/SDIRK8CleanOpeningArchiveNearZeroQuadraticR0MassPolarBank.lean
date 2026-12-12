module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0StrictBank
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reuse the exact strict pair projection for a polar.
The only concrete new coordinate is the doubled mass-polar
component of the same signed W=0 column 2. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0.FrontSlot (wordBasis)
open ArchiveQ0.ExteriorPencil (Kernels contract addKernel exteriorPolar)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (J)
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

def quadraticR0MassMatrix : Kernels R := fun i j=>(mass (i.val+j.val+1):R)

theorem quadratic_r0_mass_word_basis (g : R) :
    wordBasis g []=quadraticR0MassMatrix := rfl

def quadraticR0PolarPairWeight (M H P : Kernels R) (k l : Fin 4) : R :=
  contract (fun i j=>P i j*(M i k*H j l+H i k*M j l-M i l*H j k-H i l*M j k))

theorem quadratic_r0_polar_weight_as_difference (M H P : Kernels R) (k l : Fin 4) :
    quadraticR0PolarPairWeight M H P k l=
      quadraticR0PairWeight (addKernel M H) P k l-
        quadraticR0PairWeight M P k l-quadraticR0PairWeight H P k l := by
  simp only [quadraticR0PolarPairWeight,quadraticR0PairWeight,addKernel,contract]
  ring

theorem quadratic_r0_exterior_polar_projected (M H P Q : Kernels R) :
    exteriorPolar M H P Q=
      contract (fun k l=>quadraticR0PolarPairWeight M H P k l*Q k l) := by
  simp only [exteriorPolar,quadratic_r0_exterior_projected,quadratic_r0_polar_weight_as_difference,
    contract]
  ring

/-- The same integer scaling and same right W as c2.a, but
with the actual mass-polar moment rows in the b projection. -/
theorem quadratic_w0_column2_mass_double (g a d V₁ : R) (s : Fin 6→R) :
    2*(quadraticScaledColumns g (1+a) d V₁ s 2).b=
      -contract (fun k l=>
        (2*quadraticR0PolarPairWeight quadraticR0MassMatrix
          (quadraticR0StrictMatrix g) (quadraticW0LeftJ g a) k l)*quadraticScaledW g s k l) := by
  change 2*((-1:R)*exteriorPolar (wordBasis g []) (wordBasis g [none])
    (J g (1+a)) (quadraticScaledW g s))=_
  rw [quadratic_r0_mass_word_basis,quadratic_r0_strict_word_basis,quadratic_r0_left_J,
    quadratic_r0_exterior_polar_projected]
  simp only [contract]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
