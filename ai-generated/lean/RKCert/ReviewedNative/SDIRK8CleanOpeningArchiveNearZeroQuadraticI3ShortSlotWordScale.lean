module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortOrdinarySuffixRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Each ordinary archive word uses the four slots other
than its opening, plus slot five in E. O restores the
missing opening weight in its literal two-pair wedge. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (omitThree ordinaryPair firstMark secondMark suffixWord archive_word_shared_suffix)

variable {R : Type*} [CommRing R]

def quadraticI3SlotScaledDeck (w : Fin 6→R) (p : Fin 6→Pair R) : Fin 6→Pair R :=
  fun i=>archiveScalePair (w i) (p i)

def quadraticI3OpeningSlotScale (w : Fin 6→R) (i : Fin 3) : R :=
  w (archiveOpeningIndex (omitThree i))

def quadraticI3OpenProduct (w : Fin 6→R) : R := w 0*w 1*w 2
def quadraticI3DeckProduct (w : Fin 6→R) : R := quadraticI3OpenProduct w*w 3*w 4*w 5

def quadraticI3ShortWordSlots (i : Fin 3) : List (Fin 6) :=
  [firstMark i,secondMark i,3,4]

def quadraticI3ShortEScale (w : Fin 6→R) (i : Fin 3) : R :=
  w 5*((quadraticI3ShortWordSlots i).map w).prod

theorem quadratic_I3_short_E_opening_product (w : Fin 6→R) (i : Fin 3) :
    quadraticI3OpeningSlotScale w i*quadraticI3ShortEScale w i=quadraticI3DeckProduct w := by
  fin_cases i <;> simp [quadraticI3OpeningSlotScale,quadraticI3ShortEScale,quadraticI3DeckProduct,
    quadraticI3OpenProduct,quadraticI3ShortWordSlots,firstMark,secondMark,omitThree,archiveOpeningIndex] <;> ring

theorem quadratic_I3_short_slot_scaled_EO (g v : R) (w : Fin 6→R) (p : Fin 6→Pair R) (i : Fin 3) :
    archiveDividedE g v (quadraticI3SlotScaledDeck w p) (omitThree i)=
      quadraticI3ShortEScale w i*archiveDividedE g v p (omitThree i) ∧
    archiveParameterO g v (quadraticI3SlotScaledDeck w p) (omitThree i)=
      quadraticI3DeckProduct w*archiveParameterO g v p (omitThree i) := by
  let P:=quadraticI3SlotScaledDeck w p
  let ids:=quadraticI3ShortWordSlots i
  let d:=archiveOpeningIndex (omitThree i)
  have word (a : Fin 6→Pair R) : archivePairWord a (omitThree i)=ids.map (fun j=>some (a j)) := by
    simpa only [ids,quadraticI3ShortWordSlots,List.map_cons,List.map_nil,suffixWord] using
      archive_word_shared_suffix a i
  have hE:=archive_signed_flow_scale_prefix g v (5::ids) [] p w 0
  simp only [List.map_cons,List.append_nil,List.prod_cons] at hE
  change signedArchiveFlow g v (some (P 5)::ids.map (fun j=>some (P j))) 0=
    (w 5*(ids.map w).prod)*signedArchiveFlow g v (some (p 5)::ids.map (fun j=>some (p j))) 0 at hE
  have hO:=archive_signed_flow_scale_prefix g v ids [none] p w 0
  change signedArchiveFlow g v ((ids.map fun j=>some (P j))++[none]) 0=
    (ids.map w).prod*signedArchiveFlow g v ((ids.map fun j=>some (p j))++[none]) 0 at hO
  constructor
  · change archiveDividedE g v P (omitThree i)=_
    unfold archiveDividedE
    rw [word P,word p]
    exact hE
  · change archiveParameterO g v P (omitThree i)=_
    unfold archiveParameterO
    rw [word P,word p]
    change ((w d*(p d).x)*(w 5*(p 5).z)-(w d*(p d).z)*(w 5*(p 5).x))*
      signedArchiveFlow g v ((ids.map fun j=>some (P j))++[none]) 0=
      quadraticI3DeckProduct w*(((p d).x*(p 5).z-(p d).z*(p 5).x)*
        signedArchiveFlow g v ((ids.map fun j=>some (p j))++[none]) 0)
    rw [hO,←quadratic_I3_short_E_opening_product w i]
    change _=(w d*(w 5*(ids.map w).prod))*_
    ring

theorem quadratic_I3_short_scaled_ordinary_pair (w : Fin 6→R) (p : Fin 6→Pair R) (i : Fin 3) :
    ordinaryPair (quadraticI3SlotScaledDeck w p) i=
      archiveScalePair (quadraticI3OpeningSlotScale w i) (ordinaryPair p i) := rfl

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
