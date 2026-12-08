module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericJetAlgebra
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryHeadDiv
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Leading ordinary zero-center rows are scalar multiples of
[F(a),eps*a²,−eps*a³]. The two exceptional clock values 2 and 921
give nonzero determinants; the generic chart reuses the live BE
proof but needs its separately paid first-order determinant. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

section Ring
variable {R : Type*} [CommRing R]

def zeroResidueRow (u a : R) : Vec3 R :=
  ⟨ordinaryForwardPoly u a,(2+4*u)*a^2,-(2+4*u)*a^3⟩

theorem zero_ordinary_row_scale (u a last C : R) :
    ordinaryMomentRow 0 u 0 a (C*last) (C*(a-last))=
      Vec3.scale (-4*C*a*(3+last)) (zeroResidueRow u a) := by
  obtain ⟨B,Z⟩:=zero_base_rear_brackets a last C
  apply Vec3.eq_fields
  · simp only [ordinaryMomentRow,Vec3.scale,zeroResidueRow,zero_sub]
    rw [B]
    ring
  · simp only [ordinaryMomentRow,Vec3.scale,zeroResidueRow,zero_sub]
    rw [Z]
    ring
  · simp only [ordinaryMomentRow,Vec3.scale,zeroResidueRow,zero_sub]
    rw [Z]
    ring

theorem zero_determinants_literal :
    det3 (zeroResidueRow (559:R) 560) (zeroResidueRow 559 1119) (zeroResidueRow 559 2)=
      (688:R)+1031*3519296649848783555632 ∧
    det3 (zeroResidueRow (559:R) 560) (zeroResidueRow 559 1119) (zeroResidueRow 559 921)=
      (606:R)+1031*1943572106898378831054 := by
  norm_num [zeroResidueRow,ordinaryForwardPoly,det3]

theorem zero_A_divided_factors_literal (h : Head4 R) (r : R) (fit : r=2*h.eval 1) :
    ordinaryHeadEDiv 0 1 [1119,921,2,1] h r=1034679*h.eval 1 ∧
    ordinaryHeadEDiv 0 1 [560,921,2,1] h r=518722*h.eval 1 ∧
    ordinaryHeadEDiv 0 1 [560,1119,2,1] h r=629998*h.eval 1 := by
  rw [fit]
  norm_num [ordinaryHeadEDiv,ordinaryMarkDiv,ordinaryMarkFlow_zero]
  constructor
  · ring
  · constructor <;> ring

end Ring

private theorem value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro h
  rw [h,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

variable {R : Type*} [Field R]

theorem zero_residue_det_ne (u k : R) (hp : (1031:R)=0) (orientation : u=559)
    (third : k=2 ∨ k=921) :
    det3 (zeroResidueRow u (1+u)) (zeroResidueRow u (1+2*u)) (zeroResidueRow u k)≠0 := by
  have first : (1+(559:R))=560:=by norm_num
  have second : (1+2*(559:R))=1119:=by norm_num
  rw [orientation,first,second]
  obtain ⟨D1,D2⟩:=zero_determinants_literal (R:=R)
  rw [hp,zero_mul,add_zero] at D1 D2
  rcases third with h|h
  · rw [h,D1]
    exact value_live hp 688 517 345 (by norm_num)
  · rw [h,D2]
    exact value_live hp 606 900 529 (by norm_num)

private theorem zero_leading_scale_live (d : Fin 6→R) (h : Head4 R) (i : Fin 3)
    (allLive : ∀ j,d j≠0) (mass : h.eval 0≠0) :
    ordinaryHeadLeadingScale (ordinaryInterior d i) h≠0 := by
  have prodLive : ((ordinaryInterior d i).map fun a=> -a).prod≠0:=by
    apply List.prod_ne_zero
    intro e
    obtain ⟨z,hz,ez⟩:=List.mem_map.mp e
    obtain ⟨j,_,ej⟩:=List.mem_map.mp (show z∈(ordinaryInteriorIndices i).map d from hz)
    exact allLive j (ej.trans (neg_eq_zero.mp ez))
  exact mul_ne_zero (neg_ne_zero.mpr prodLive) mass

theorem zero_ordinary_BE_live (d : Fin 6→R) (h : Head4 R) (i : Fin 3)
    (hp : (1031:R)=0) (allLive : ∀j,d j≠0) (mass : h.eval 0≠0) (plus : 3+d 5≠0) :
    ordinaryHeadBE 0 0 d h i≠0 := by
  let C:=ordinaryHeadLeadingScale (ordinaryInterior d i) h
  obtain ⟨E,O⟩:=ordinary_head_at_zero (d (ordinarySite i)) (d 5) (ordinaryInterior d i) h
  unfold ordinaryHeadBE
  rw [E,O,zero_sub,(zero_base_rear_brackets (d (ordinarySite i)) (d 5) C).1]
  have n4 : (4:R)≠0:=value_live hp _ 258 1 (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr n4)
    (zero_leading_scale_live d h i allLive mass)) (allLive (ordinarySite i))) plus

theorem zero_ordinary_head_deck_ne (u : R) (d : Fin 6→R) (h : Head4 R)
    (hp : (1031:R)=0) (orientation : u=559)
    (first : d 0=1+u) (second : d 1=1+2*u)
    (third : d 2=2 ∨ d 2=921) (plus : 3+d 5≠0)
    (allLive : ∀j,d j≠0) (mass : h.eval 0≠0) :
    ordinaryHeadMinor 0 u 0 d h≠0 := by
  let C:=fun i : Fin 3=>ordinaryHeadLeadingScale (ordinaryInterior d i) h
  let s:=fun i : Fin 3=>-(4:R)*C i*d (ordinarySite i)*(3+d 5)
  have n4 : (4:R)≠0:=value_live hp _ 258 1 (by norm_num)
  have sLive (i : Fin 3) : s i≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr n4)
    (zero_leading_scale_live d h i allLive mass)) (allLive (ordinarySite i))) plus
  have row (i : Fin 3) :
      ordinaryHeadRow 0 u 0 d h i=Vec3.scale (s i) (zeroResidueRow u (d (ordinarySite i))) := by
    obtain ⟨E,O⟩:=ordinary_head_at_zero (d (ordinarySite i)) (d 5) (ordinaryInterior d i) h
    unfold ordinaryHeadRow
    rw [E,O]
    exact zero_ordinary_row_scale u (d (ordinarySite i)) (d 5) (C i)
  unfold ordinaryHeadMinor
  rw [row 0,row 1,row 2,det3_scale_rows]
  change (s 0*s 1*s 2)*det3 (zeroResidueRow u (d 0)) (zeroResidueRow u (d 1))
    (zeroResidueRow u (d 2))≠0
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (sLive 0) (sLive 1)) (sLive 2))
  rw [first,second]
  exact zero_residue_det_ne u (d 2) hp orientation third

theorem zero_A_divided_deck_ne (u : R) (d : Fin 6→R) (h : Head4 R) (r : R)
    (hp : (1031:R)=0) (orientation : u=559)
    (first : d 0=1+u) (second : d 1=1+2*u)
    (third : d 2=921) (fourth : d 3=2) (fifth : d 4=1) (last : d 5=1)
    (mass : h.eval 1≠0) (fit : r=2*h.eval 1) :
    ordinaryHeadMinorDiv 0 u 0 d h r≠0 := by
  let C:=fun i : Fin 3=>ordinaryHeadEDiv 0 1 (ordinaryInterior d i) h r
  have d0 : d 0=560:=by rw [first,orientation];norm_num
  have d1 : d 1=1119:=by rw [second,orientation];norm_num
  obtain ⟨F0,F1,F2⟩:=zero_A_divided_factors_literal h r fit
  have c0 : C 0=1034679*h.eval 1:=by
    change ordinaryHeadEDiv 0 1 [d 1,d 2,d 3,d 4] h r=_
    rw [d1,third,fourth,fifth]
    exact F0
  have c1 : C 1=518722*h.eval 1:=by
    change ordinaryHeadEDiv 0 1 [d 0,d 2,d 3,d 4] h r=_
    rw [d0,third,fourth,fifth]
    exact F1
  have c2 : C 2=629998*h.eval 1:=by
    change ordinaryHeadEDiv 0 1 [d 0,d 1,d 3,d 4] h r=_
    rw [d0,d1,fourth,fifth]
    exact F2
  have CLive (i : Fin 3) : C i≠0:=by
    fin_cases i
    · change C 0≠0
      rw [c0]
      exact mul_ne_zero (value_live hp _ 234 234835 (by norm_num)) mass
    · change C 1≠0
      rw [c1]
      exact mul_ne_zero (value_live hp _ 8 4025 (by norm_num)) mass
    · change C 2≠0
      rw [c2]
      exact mul_ne_zero (value_live hp _ 615 375799 (by norm_num)) mass
  have dLive (i : Fin 3) : d (ordinarySite i)≠0:=by
    fin_cases i
    · change d 0≠0
      rw [d0]
      exact value_live hp _ 753 409 (by norm_num)
    · change d 1≠0
      rw [d1]
      exact value_live hp _ 949 1030 (by norm_num)
    · change d 2≠0
      rw [third]
      exact value_live hp _ 478 427 (by norm_num)
  let s:=fun i : Fin 3=>-(4:R)*C i*d (ordinarySite i)*4
  have n4 : (4:R)≠0:=value_live hp _ 258 1 (by norm_num)
  have sLive (i : Fin 3) : s i≠0:=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr n4) (CLive i)) (dLive i)) n4
  have row (i : Fin 3) :
      ordinaryHeadRowDiv 0 u 0 d h r i=Vec3.scale (s i) (zeroResidueRow u (d (ordinarySite i))) := by
    unfold ordinaryHeadRowDiv
    rw [last,ordinary_divided_head_at_last_one]
    change ordinaryMomentRow 0 u 0 (d (ordinarySite i)) (C i) (C i*(d (ordinarySite i)-1))=_
    simpa only [mul_one,show (3+1:R)=4 by norm_num] using
      zero_ordinary_row_scale u (d (ordinarySite i)) 1 (C i)
  unfold ordinaryHeadMinorDiv
  rw [row 0,row 1,row 2,det3_scale_rows]
  change (s 0*s 1*s 2)*det3 (zeroResidueRow u (d 0)) (zeroResidueRow u (d 1))
    (zeroResidueRow u (d 2))≠0
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (sLive 0) (sLive 1)) (sLive 2))
  rw [first,second]
  exact zero_residue_det_ne u (d 2) hp orientation (Or.inr third)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
