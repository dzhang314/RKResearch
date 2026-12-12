module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0WPacketRead
import Mathlib.Tactic.Ring

@[expose] public section

/-! The stock clock/strict polar, and the c2.c specialization
of the same right-W packet already used for c2.a and c2.b. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0 (basisMoment readTerminal)
open ArchiveQ0.FrontSlot (wordBasis)
open ArchiveQ0.ExteriorPencil (Kernels contract exteriorPolar)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (J)
open IntegralWord (affine mass)
open IntegerPolyRootReplay (ZP eval)

variable {R : Type*} [CommRing R]

def quadraticR0ClockMatrix : Kernels R :=
  fun i j=>((i.val+1:ℕ):R)*(mass (i.val+j.val+2):R)

theorem quadratic_r0_clock_word_basis (g : R) :
    wordBasis g [some 0]=quadraticR0ClockMatrix := by
  funext i j
  have e : i.val+1+j.val+1=i.val+j.val+2 := by omega
  simp only [wordBasis,quadraticR0ClockMatrix,List.map_cons,List.map_nil,affine,readTerminal,
    basisMoment,e,mul_one,zero_mul,sub_zero]

theorem quadratic_w0_column2_clock_double (g a d V₁ : R) (s : Fin 6→R) :
    2*(quadraticScaledColumns g (1+a) d V₁ s 2).c=
      -contract (fun k l=>
        (2*quadraticR0PolarPairWeight quadraticR0ClockMatrix
          (quadraticR0StrictMatrix g) (quadraticW0LeftJ g a) k l)*quadraticScaledW g s k l) := by
  change 2*((-1:R)*exteriorPolar (wordBasis g [some 0]) (wordBasis g [none])
    (J g (1+a)) (quadraticScaledW g s))=_
  rw [quadratic_r0_clock_word_basis,quadratic_r0_strict_word_basis,quadratic_r0_left_J,
    quadratic_r0_exterior_polar_projected]
  simp only [contract]
  ring

theorem quadratic_w0_c2_clock_circuit_of_weights (t a z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (hz : z^4=10*z^2-1) (ha : z^3-9*z=2*a)
    (fit : ∀ i : Fin 6,eval (w i 0) t+a*eval (w i 1) t=
      quadraticR0PolarPairWeight quadraticR0ClockMatrix (quadraticR0StrictMatrix t)
        (quadraticW0LeftJ t a) (quadraticC2Pair i).1 (quadraticC2Pair i).2) :
    quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t
      (quadraticC2FullExpr (quadraticC2TExpr d p) w j))=
      2*(quadraticScaledColumns t (1+a) (d:R) (quadraticTapeRead t z (p 0))
        (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k))) 2).c := by
  rw [quadratic_r0_w_packet_read t a z d p w hz ha,quadratic_w0_column2_clock_double,
    quadratic_c2_contract_pairs]
  simp only [fit]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
