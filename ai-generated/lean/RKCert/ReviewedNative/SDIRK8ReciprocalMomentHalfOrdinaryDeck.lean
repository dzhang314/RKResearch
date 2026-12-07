module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfOrdinaryResidue
import Mathlib.Algebra.BigOperators.Ring.List

@[expose] public section

/-! The complete half-center obstruction for integral normalized clock
decks. The determinant uses the first three physical incidences only. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R : Type*} [Field R]

theorem half_ordinary_deck_ne (u v : R) (d : Fin 6→R) (hp : (1031:R)=0)
    (orientation : u=559) (center : 2*v=1)
    (first : d 0=1+u) (second : d 1=1+2*u)
    (third : d 2=1 ∨ d 2=2) (last : d 5= -1)
    (allLive : ∀ j : Fin 6,d j≠0) : ordinaryDeckMinor 0 u v d≠0 := by
  let C:=fun i : Fin 3=>ordinaryLeadingScale v (ordinaryInterior d i)
  have prodLive (i : Fin 3) : ((ordinaryInterior d i).map fun a=> -a).prod≠0:=by
    apply List.prod_ne_zero
    intro h
    obtain ⟨z,hz,e⟩:=List.mem_map.mp h
    obtain ⟨j,_,ej⟩:=List.mem_map.mp (show z∈(ordinaryInteriorIndices i).map d from hz)
    exact allLive j (ej.trans (neg_eq_zero.mp e))
  have live (i : Fin 3) : C i≠0 :=
    half_ordinary_leading_scale_ne v _ hp center (prodLive i)
  have row (i : Fin 3) :
      ordinaryDeckRow 0 u v d i=
        ordinaryMomentRow 0 u v (d (ordinarySite i)) (-C i) (C i*(d (ordinarySite i)+1)) := by
    obtain ⟨E,O⟩:=ordinary_divided_at_zero v (d (ordinarySite i)) (d 5) (ordinaryInterior d i)
    unfold ordinaryDeckRow
    rw [E,O,last]
    change ordinaryMomentRow 0 u v (d (ordinarySite i)) (C i*(-1)) (C i*(d (ordinarySite i)-(-1)))=_
    simp only [mul_neg,mul_one,sub_neg_eq_add]
  have r0:=row (0:Fin 3)
  have r1:=row (1:Fin 3)
  have r2:=row (2:Fin 3)
  change ordinaryDeckRow 0 u v d 0=ordinaryMomentRow 0 u v (d 0) (-C 0) (C 0*(d 0+1)) at r0
  change ordinaryDeckRow 0 u v d 1=ordinaryMomentRow 0 u v (d 1) (-C 1) (C 1*(d 1+1)) at r1
  change ordinaryDeckRow 0 u v d 2=ordinaryMomentRow 0 u v (d 2) (-C 2) (C 2*(d 2+1)) at r2
  unfold ordinaryDeckMinor
  rw [r0,r1,r2,first,second]
  exact half_ordinary_rows_ne u v (d 2) (C 0) (C 1) (C 2) hp orientation center third
    (live 0) (live 1) (live 2)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
