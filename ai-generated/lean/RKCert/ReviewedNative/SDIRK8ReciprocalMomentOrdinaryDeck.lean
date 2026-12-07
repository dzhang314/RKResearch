module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryNodal
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryRows
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

@[expose] public section

/-! All three ordinary incidence rows share a single literal six-clock
deck. Every construction is polynomial and commutes with ring maps. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R S Q : Type*} [CommRing R] [CommRing S] [CommRing Q]

def ordinaryPick (i : Fin 3) : Fin 4 := ⟨i.val,by have h:=i.isLt;omega⟩
def ordinarySite (i : Fin 3) : Fin 6 := ⟨i.val,by have h:=i.isLt;omega⟩

def ordinaryInteriorIndices (i : Fin 3) : List (Fin 6) :=
  if i=0 then [1,2,3,4] else if i=1 then [0,2,3,4] else [0,1,3,4]

def ordinaryInterior (d : Fin 6→R) (i : Fin 3) : List R :=
  (ordinaryInteriorIndices i).map d

theorem ordinaryInterior_length (d : Fin 6→R) (i : Fin 3) :
    (ordinaryInterior d i).length=4 := by
  fin_cases i <;> rfl

theorem ordinaryInterior_map (f : R→+*S) (d : Fin 6→R) (i : Fin 3) :
    (ordinaryInterior d i).map f=ordinaryInterior (fun j=>f (d j)) i := by
  simp only [ordinaryInterior,List.map_map,Function.comp_def]

def ordinaryDeckRow (x u v : R) (d : Fin 6→R) (i : Fin 3) : Vec3 R :=
  ordinaryMomentRow x u v (d (ordinarySite i))
    (ordinaryDividedE x v (d 5) (ordinaryInterior d i))
    (ordinaryDividedO x v (d (ordinarySite i)) (d 5) (ordinaryInterior d i))

def ordinaryDeckMinor (x u v : R) (d : Fin 6→R) : R :=
  det3 (ordinaryDeckRow x u v d 0) (ordinaryDeckRow x u v d 1) (ordinaryDeckRow x u v d 2)

theorem ordinaryDeckRow_map (f : R→+*S) (x u v : R) (d : Fin 6→R) (i : Fin 3) :
    (ordinaryDeckRow x u v d i).map f=
      ordinaryDeckRow (f x) (f u) (f v) (fun j=>f (d j)) i := by
  simp only [ordinaryDeckRow,ordinaryMomentRow_map,ordinaryDividedE_map,
    ordinaryDividedO_map,ordinaryInterior_map]

theorem ordinaryDeckMinor_map (f : R→+*S) (x u v : R) (d : Fin 6→R) :
    f (ordinaryDeckMinor x u v d)=ordinaryDeckMinor (f x) (f u) (f v) (fun j=>f (d j)) := by
  simp only [ordinaryDeckMinor,map_det3,ordinaryDeckRow_map]

/-- An equality of physical field values transports first through the
injective integral-model map and then through the residue map. -/
theorem ordinary_deck_reduction_zero (f : R→+*S) (r : R→+*Q)
    (injective : Function.Injective f) (x u v : R) (d : Fin 6→R)
    (van : ordinaryDeckMinor (f x) (f u) (f v) (fun j=>f (d j))=0) :
    ordinaryDeckMinor (r x) (r u) (r v) (fun j=>r (d j))=0 := by
  have z : ordinaryDeckMinor x u v d=0 := by
    apply injective
    rw [ordinaryDeckMinor_map,map_zero,van]
  have e:=congrArg r z
  rw [ordinaryDeckMinor_map,map_zero] at e
  exact e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
