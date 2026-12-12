module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0JPacket
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0C3ProjectionBank
import Mathlib.Tactic.Ring

@[expose] public section

/-! The three stock components of signed column 1 share the
same left W projection as column 3. They differ only in the
right affine kernel and the minus sign of the stock column. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0.FrontSlot (wordBasis)
open ArchiveQ0.ExteriorPencil (Kernels Y contract exteriorValue exteriorPolar)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open IntegerPolyRootReplay (ZP eval)

variable {R : Type*} [CommRing R]

private theorem quadratic_c1_left_W_projected (coord : QuadraticC3Coordinate)
    (g a : R) (ha : a^2=2) (Q : Kernels R) :
    quadraticC3Select coord (Y g (W g (1+a)) Q)=
      contract (fun k l=>quadraticC3LeftWeight coord g a k l*Q k l) := by
  cases coord
  · change exteriorValue (wordBasis g [none]) (W g (1+a)) Q=_
    rw [quadratic_r0_strict_word_basis,quadratic_r0_left_W g a ha,quadratic_r0_exterior_projected]
    rfl
  · change exteriorPolar (wordBasis g []) (wordBasis g [none]) (W g (1+a)) Q=_
    rw [quadratic_r0_mass_word_basis,quadratic_r0_strict_word_basis,quadratic_r0_left_W g a ha,
      quadratic_r0_exterior_polar_projected]
    rfl
  · change exteriorPolar (wordBasis g [some 0]) (wordBasis g [none]) (W g (1+a)) Q=_
    rw [quadratic_r0_clock_word_basis,quadratic_r0_strict_word_basis,quadratic_r0_left_W g a ha,
      quadratic_r0_exterior_polar_projected]
    rfl

theorem quadratic_w0_column1_projection_double (coord : QuadraticC3Coordinate)
    (g a d V₁ : R) (ha : a^2=2) :
    2*quadraticC3Select coord (scale (-1) (Y g (W g (1+a)) (quadraticScaledJ g d V₁)))=
      -contract (fun k l=>
        (2*quadraticC3LeftWeight coord g a k l)*quadraticScaledJ g d V₁ k l) := by
  rw [quadratic_c3_select_scale,quadratic_c1_left_W_projected coord g a ha]
  simp only [contract]
  ring

theorem quadratic_w0_c1_projection_circuit_of_neg_weights (coord : QuadraticC3Coordinate)
    (t a z : R) (d : ℤ) (p : QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP)
    (hz : z^4=10*z^2-1) (ho : z^3-9*z=2*a) (ha : a^2=2)
    (fit : ∀ i : Fin 6,eval (w i 0) t+a*eval (w i 1) t=
      -quadraticC3LeftWeight coord t a (quadraticC2Pair i).1 (quadraticC2Pair i).2) :
    quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t (quadraticC1FullExpr d p w j))=
      2*quadraticC3Select coord (scale (-1)
        (Y t (W t (1+a)) (quadraticScaledJ t (d:R) (quadraticTapeRead t z p)))) := by
  rw [quadratic_r0_j_packet_read t a z d p w hz ho,
    quadratic_w0_column1_projection_double coord _ _ _ _ ha,quadratic_c2_contract_pairs]
  simp only [fit,quadraticC2Sum]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
