module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortSlotWordScale
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact ordinary row ledger. Let K be the product of all
six slot weights and s_i the omitted opening weight. Then
BE has factor K, ZE has K*s_i², and A has K*s_i³ plus the
independent forward coefficient scale. The wedge keeps its sign. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (omitThree ordinaryPair)

variable {R : Type*} [CommRing R]

def quadraticI3SlotScaledOpenings (w : Fin 6→R) (n : Fin 3→R) : Fin 3→R :=
  fun i=>quadraticI3OpeningSlotScale w i*n i

private theorem i3_short_bracket_slot_scale (g v x z s r E O : R) :
    archiveDividedBE v (g*(s*z)) (s*z-s*x) (r*E) ((s*r)*O)=
      (s*r)*archiveDividedBE v (g*z) (z-x) E O ∧
    archiveDividedZE v (g*(s*z)) (s*z-s*x) (r*E) ((s*r)*O)=
      ((s*r)*s^2)*archiveDividedZE v (g*z) (z-x) E O := by
  constructor <;> simp only [archiveDividedBE,archiveDividedZE,archiveRearD,archiveRearT,archiveRearPWithoutBeta] <;> ring

theorem quadratic_I3_short_BZ_slot_scale (g v : R) (w : Fin 6→R) (p : Fin 6→Pair R) (i : Fin 3) :
    quadraticI3ShortB g v (quadraticI3SlotScaledDeck w p) i=
      quadraticI3DeckProduct w*quadraticI3ShortB g v p i ∧
    quadraticI3ShortZ g v (quadraticI3SlotScaledDeck w p) i=
      (quadraticI3DeckProduct w*(quadraticI3OpeningSlotScale w i)^2)*quadraticI3ShortZ g v p i := by
  obtain ⟨e,o⟩:=quadratic_I3_short_slot_scaled_EO g v w p i
  have h:=i3_short_bracket_slot_scale g v (ordinaryPair p i).x (ordinaryPair p i).z
    (quadraticI3OpeningSlotScale w i) (quadraticI3ShortEScale w i)
    (archiveDividedE g v p (omitThree i)) (archiveParameterO g v p (omitThree i))
  rw [quadratic_I3_short_E_opening_product w i] at h
  simpa only [quadraticI3ShortB,quadraticI3ShortZ,quadratic_I3_short_scaled_ordinary_pair,
    archiveScalePair,e,o] using h

theorem quadratic_I3_short_forward_slot_scale (a : Fin 3→R) (f s x z : R) :
    archiveForwardP (fun i=>f*a i) (s*x) (s*z)=f*s^3*archiveForwardP a x z := by
  simp only [archiveForwardP]
  ring

theorem quadratic_I3_short_A_slot_scale (g v f : R) (a : Fin 3→R) (w : Fin 6→R)
    (p : Fin 6→Pair R) (n : Fin 3→R) (i : Fin 3) :
    quadraticI3ShortA g v (fun j=>f*a j) (quadraticI3SlotScaledDeck w p) (quadraticI3SlotScaledOpenings w n) i=
      ((f*quadraticI3DeckProduct w)*(quadraticI3OpeningSlotScale w i)^3)*quadraticI3ShortA g v a p n i := by
  have h:=(quadratic_I3_short_BZ_slot_scale g v w p i).1
  simp only [quadraticI3ShortA,quadraticI3SlotScaledOpenings,quadratic_I3_short_scaled_ordinary_pair,
    archiveScalePair,quadratic_I3_short_forward_slot_scale,h]
  ring

theorem quadratic_I3_short_wedge_slot_scale (w : Fin 6→R) (p : Fin 6→Pair R) (n : Fin 3→R) (i j : Fin 3) :
    quadraticI3ShortWedge (quadraticI3SlotScaledDeck w p) (quadraticI3SlotScaledOpenings w n) i j=
      (quadraticI3OpeningSlotScale w i*quadraticI3OpeningSlotScale w j)*quadraticI3ShortWedge p n i j := by
  simp only [quadraticI3ShortWedge,quadraticI3SlotScaledOpenings,quadratic_I3_short_scaled_ordinary_pair,archiveScalePair]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
