module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortSlotRowScale
import Mathlib.Tactic.Ring

@[expose] public section

/-! The signed ordinary incidence has one forward entry,
two Z entries and the complementary wedge in each term.
The common row/product multiplier stays outside any tape. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (omitThree)

variable {R : Type*} [CommRing R]

def quadraticI3SignedShort (A Z : Fin 3→R) (W : Fin 3→Fin 3→R) : R :=
  A 0*Z 1*Z 2*W 1 2-A 1*Z 0*Z 2*W 0 2+A 2*Z 0*Z 1*W 0 1

theorem quadratic_I3_short_signed (g v : R) (a : Fin 3→R) (p : Fin 6→Pair R) (n : Fin 3→R) :
    quadraticI3Short g v a p n=quadraticI3SignedShort
      (quadraticI3ShortA g v a p n) (quadraticI3ShortZ g v p) (quadraticI3ShortWedge p n) := rfl

theorem quadratic_I3_signed_short_row_scale (c d : R) (r A Z : Fin 3→R) (W : Fin 3→Fin 3→R) :
    quadraticI3SignedShort
      (fun i=>(c*r i^3)*A i) (fun i=>(d*r i^2)*Z i) (fun i j=>(r i*r j)*W i j)=
      (c*d^2)*(r 0*r 1*r 2)^3*quadraticI3SignedShort A Z W := by
  simp only [quadraticI3SignedShort]
  ring

theorem quadratic_I3_short_slot_ledger (g v f : R) (a : Fin 3→R) (w : Fin 6→R)
    (p : Fin 6→Pair R) (n : Fin 3→R) :
    quadraticI3Short g v (fun j=>f*a j) (quadraticI3SlotScaledDeck w p) (quadraticI3SlotScaledOpenings w n)=
      (f*(quadraticI3DeckProduct w)^3*(quadraticI3OpenProduct w)^3)*quadraticI3Short g v a p n := by
  have A (i : Fin 3) := quadratic_I3_short_A_slot_scale g v f a w p n i
  have Z (i : Fin 3) := (quadratic_I3_short_BZ_slot_scale g v w p i).2
  have W (i j : Fin 3) := quadratic_I3_short_wedge_slot_scale w p n i j
  have h := quadratic_I3_signed_short_row_scale (f*quadraticI3DeckProduct w) (quadraticI3DeckProduct w)
    (quadraticI3OpeningSlotScale w) (quadraticI3ShortA g v a p n) (quadraticI3ShortZ g v p) (quadraticI3ShortWedge p n)
  rw [quadratic_I3_short_signed,quadratic_I3_short_signed]
  simp only [quadraticI3SignedShort,A,Z,W]
  simp only [quadraticI3SignedShort] at h
  rw [show quadraticI3OpeningSlotScale w 0*quadraticI3OpeningSlotScale w 1*quadraticI3OpeningSlotScale w 2=
    quadraticI3OpenProduct w from rfl] at h
  rw [h]
  ring

def quadraticI3IntegerSlotWeights (l s : R) : Fin 6→R := ![2,1,l,s,s,l]

theorem quadratic_I3_short_integer_slot_ledger (g v l s : R) (a : Fin 3→R)
    (p : Fin 6→Pair R) (n : Fin 3→R) :
    quadraticI3Short g v (fun j=>2*a j)
      (quadraticI3SlotScaledDeck (quadraticI3IntegerSlotWeights l s) p)
      (quadraticI3SlotScaledOpenings (quadraticI3IntegerSlotWeights l s) n)=
        ((2:R)^7*l^9*s^6)*quadraticI3Short g v a p n := by
  rw [quadratic_I3_short_slot_ledger]
  simp [quadraticI3IntegerSlotWeights,quadraticI3DeckProduct,quadraticI3OpenProduct] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
