module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0C3LeftWBank
import Mathlib.Tactic.Ring

@[expose] public section

/-! Choose the strict, mass-polar or clock-polar projection of
the same positive stock column 3. The actual left W identity and
negative-input convention of the paid right-W packet are unchanged. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open ArchiveQ0.FrontSlot (wordBasis)
open ArchiveQ0.ExteriorPencil (Kernels contract exteriorPolar)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open IntegerPolyRootReplay (ZP eval)

inductive QuadraticC3Coordinate
  | strict
  | mass
  | clock

def quadraticC3Select {R : Type*} : QuadraticC3Coordinate→Segre.Col R→R
  | .strict,p => p.a
  | .mass,p => p.b
  | .clock,p => p.c

variable {R : Type*} [CommRing R]

def quadraticC3LeftWeight (coord : QuadraticC3Coordinate) (g a : R) : Kernels R :=
  match coord with
  | .strict => quadraticR0PairWeight (quadraticR0StrictMatrix g) (quadraticW0LeftW g a)
  | .mass => quadraticR0PolarPairWeight quadraticR0MassMatrix
      (quadraticR0StrictMatrix g) (quadraticW0LeftW g a)
  | .clock => quadraticR0PolarPairWeight quadraticR0ClockMatrix
      (quadraticR0StrictMatrix g) (quadraticW0LeftW g a)

theorem quadratic_c3_select_scale (coord : QuadraticC3Coordinate) (d : R) (p : Segre.Col R) :
    quadraticC3Select coord (scale d p)=d*quadraticC3Select coord p := by
  cases coord <;> rfl

private theorem c3_polar_left_W_double (g a : R) (ha : a^2=2) (M Q : Kernels R) :
    2*exteriorPolar M (wordBasis g [none]) (W g (1+a)) Q=
      contract (fun k l=>
        (2*quadraticR0PolarPairWeight M (quadraticR0StrictMatrix g) (quadraticW0LeftW g a) k l)*
          Q k l) := by
  rw [quadratic_r0_strict_word_basis,quadratic_r0_left_W g a ha,quadratic_r0_exterior_polar_projected]
  simp only [contract]
  ring

theorem quadratic_w0_column3_projection_double (coord : QuadraticC3Coordinate)
    (g a d V₁ : R) (ha : a^2=2) (s : Fin 6→R) :
    2*quadraticC3Select coord (quadraticScaledColumns g (1+a) d V₁ s 3)=
      contract (fun k l=>
        (2*quadraticC3LeftWeight coord g a k l)*quadraticScaledW g s k l) := by
  cases coord
  · exact quadratic_w0_column3_strict_double g a d V₁ ha s
  · change 2*exteriorPolar (wordBasis g []) (wordBasis g [none]) (W g (1+a))
      (quadraticScaledW g s)=_
    rw [quadratic_r0_mass_word_basis]
    exact c3_polar_left_W_double g a ha quadraticR0MassMatrix (quadraticScaledW g s)
  · change 2*exteriorPolar (wordBasis g [some 0]) (wordBasis g [none]) (W g (1+a))
      (quadraticScaledW g s)=_
    rw [quadratic_r0_clock_word_basis]
    exact c3_polar_left_W_double g a ha quadraticR0ClockMatrix (quadraticScaledW g s)

theorem quadratic_w0_c3_projection_circuit_of_neg_weights (coord : QuadraticC3Coordinate)
    (t a z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP)
    (hz : z^4=10*z^2-1) (ho : z^3-9*z=2*a) (ha : a^2=2)
    (fit : ∀ i : Fin 6,eval (w i 0) t+a*eval (w i 1) t=
      -quadraticC3LeftWeight coord t a (quadraticC2Pair i).1 (quadraticC2Pair i).2) :
    quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t
      (quadraticC2FullExpr (quadraticC2TExpr d p) w j))=
      2*quadraticC3Select coord (quadraticScaledColumns t (1+a) (d:R)
        (quadraticTapeRead t z (p 0))
        (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k))) 3) := by
  rw [quadratic_r0_positive_w_packet_of_neg_weights t a z d p w _ hz ho fit,
    quadratic_w0_column3_projection_double coord _ _ _ _ ha,quadratic_c2_contract_pairs]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
