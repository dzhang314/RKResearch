module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryHead
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! After removing the common signed-head factors, the ordinary
one-center rows are scalar multiples of [F(a),−eps*a,eps*a²].
The same two literal three-row determinants cover both one branches. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

section Ring
variable {R : Type*} [CommRing R]

def oneResidueRow (u a : R) : Vec3 R :=
  ⟨ordinaryForwardPoly u a,-(2+4*u)*a,(2+4*u)*a^2⟩

theorem one_rear_bracket_values (a last C : R) :
    momentBE 1 1 (-a) (C*last) (C*(a-last))=12*C*a*(2+last) ∧
    momentZE 1 1 (-a) (C*last) (C*(a-last))= -12*C*a^2*(2+last) := by
  constructor
  · norm_num [momentBE,momentRearD,momentBeta,momentFeed,momentS1,momentS2]
    ring
  · norm_num [momentZE,momentRearT,momentRearP,momentBeta,momentFeed,momentS0,momentS1,momentS2]
    ring

theorem one_ordinary_row_scale (u a last C : R) :
    ordinaryMomentRow 0 u 1 a (C*last) (C*(a-last))=
      Vec3.scale (12*C*a*(2+last)) (oneResidueRow u a) := by
  obtain ⟨B,Z⟩:=one_rear_bracket_values a last C
  apply Vec3.eq_fields
  · simp only [ordinaryMomentRow,Vec3.scale,oneResidueRow,zero_sub]
    rw [B]
    ring
  · simp only [ordinaryMomentRow,Vec3.scale,oneResidueRow,zero_sub]
    rw [Z]
    ring
  · simp only [ordinaryMomentRow,Vec3.scale,oneResidueRow,zero_sub]
    rw [Z]
    ring

theorem one_determinants_literal :
    det3 (oneResidueRow (559:R) 560) (oneResidueRow 559 1119) (oneResidueRow 559 1)=
      (466:R)+1031*2367397791185663590114 ∧
    det3 (oneResidueRow (559:R) 560) (oneResidueRow 559 1119) (oneResidueRow 559 921)=
      (538:R)+1031*(-249372525747817624398998) := by
  norm_num [oneResidueRow,ordinaryForwardPoly,det3]

end Ring

variable {R : Type*} [Field R]

private theorem live_of_integer_identity (hp : (1031:R)=0) (n k q : R)
    (e : n*k=1+1031*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

theorem one_residue_det_ne (u k : R) (hp : (1031:R)=0) (orientation : u=559)
    (third : k=1 ∨ k=921) :
    det3 (oneResidueRow u (1+u)) (oneResidueRow u (1+2*u)) (oneResidueRow u k)≠0 := by
  have first : (1+(559:R))=560:=by norm_num
  have second : (1+2*(559:R))=1119:=by norm_num
  rw [orientation,first,second]
  obtain ⟨D1,D2⟩:=one_determinants_literal (R:=R)
  rw [hp,zero_mul,add_zero] at D1 D2
  rcases third with h|h
  · rw [h,D1]
    exact live_of_integer_identity hp 466 604 273 (by norm_num)
  · rw [h,D2]
    exact live_of_integer_identity hp 538 527 275 (by norm_num)

theorem one_ordinary_head_deck_ne (u : R) (d : Fin 6→R) (h : Head4 R)
    (hp : (1031:R)=0) (orientation : u=559)
    (first : d 0=1+u) (second : d 1=1+2*u)
    (third : d 2=1 ∨ d 2=921) (plus : 2+d 5≠0)
    (allLive : ∀ j : Fin 6,d j≠0) (mass : h.eval 0≠0) :
    ordinaryHeadMinor 0 u 1 d h≠0 := by
  let C:=fun i : Fin 3=>ordinaryHeadLeadingScale (ordinaryInterior d i) h
  let s:=fun i : Fin 3=>(12:R)*C i*d (ordinarySite i)*(2+d 5)
  have prodLive (i : Fin 3) : ((ordinaryInterior d i).map fun a=> -a).prod≠0:=by
    apply List.prod_ne_zero
    intro e
    obtain ⟨z,hz,ez⟩:=List.mem_map.mp e
    obtain ⟨j,_,ej⟩:=List.mem_map.mp (show z∈(ordinaryInteriorIndices i).map d from hz)
    exact allLive j (ej.trans (neg_eq_zero.mp ez))
  have cLive (i : Fin 3) : C i≠0 :=
    mul_ne_zero (neg_ne_zero.mpr (prodLive i)) mass
  have n12 : (12:R)≠0:=live_of_integer_identity hp _ 86 1 (by norm_num)
  have sLive (i : Fin 3) : s i≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero n12 (cLive i)) (allLive (ordinarySite i))) plus
  have row (i : Fin 3) :
      ordinaryHeadRow 0 u 1 d h i=Vec3.scale (s i) (oneResidueRow u (d (ordinarySite i))) := by
    obtain ⟨E,O⟩:=ordinary_head_at_zero (d (ordinarySite i)) (d 5) (ordinaryInterior d i) h
    unfold ordinaryHeadRow
    rw [E,O]
    exact one_ordinary_row_scale u (d (ordinarySite i)) (d 5) (C i)
  unfold ordinaryHeadMinor
  rw [row 0,row 1,row 2,det3_scale_rows]
  change (s 0*s 1*s 2)*det3 (oneResidueRow u (d 0)) (oneResidueRow u (d 1))
    (oneResidueRow u (d 2))≠0
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (sLive 0) (sLive 1)) (sLive 2))
  rw [first,second]
  exact one_residue_det_ne u (d 2) hp orientation third

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
