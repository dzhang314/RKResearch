module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryHead
import Mathlib.Tactic.Ring

@[expose] public section

/-! If the normalized head's zeroth read is x*r, divide the common
ordinary word factor exactly by a recurrence, before reducing.
This needs no inverse marked clocks and no truncated word table. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R S Q : Type*} [CommRing R] [CommRing S] [CommRing Q]

def ordinaryMarkDiv (x : R) : List R→(ℕ→R)→R→R
  | [],_,r=>r
  | a::as,h,r=>ordinaryMarkFlow x as h 1-a*ordinaryMarkDiv x as h r

theorem ordinaryMarkDiv_pays (x : R) (as : List R) (h : ℕ→R) (r : R)
    (fit : h 0=x*r) :
    ordinaryMarkFlow x as h 0=x*ordinaryMarkDiv x as h r := by
  induction as with
  | nil=>exact fit
  | cons a as ih=>
    simp only [ordinaryMarkFlow,ordinaryMarkDiv,Nat.zero_add,Nat.cast_one,one_mul]
    rw [ih]
    ring

theorem ordinaryMarkDiv_map (f : R→+*S) (x : R) (as : List R) (h : ℕ→R) (r : R) :
    f (ordinaryMarkDiv x as h r)=
      ordinaryMarkDiv (f x) (as.map f) (fun j=>f (h j)) (f r) := by
  induction as with
  | nil=>rfl
  | cons a as ih=>
    simp only [ordinaryMarkDiv,ordinaryMarkFlow_map,map_mul,map_sub,List.map_cons,ih]

def ordinaryHeadEDiv (x a5 : R) (as : List R) (h : Head4 R) (r : R) :=
  ordinaryMarkDiv x (a5::as) h.eval r

def ordinaryHeadODiv (x a a5 : R) (as : List R) (h : Head4 R) (r : R) :=
  (a-a5)*ordinaryMarkDiv x as (ordinaryHop x h.eval) (h.eval 1-r)

def ordinaryHeadRowDiv (x u v : R) (d : Fin 6→R) (h : Head4 R) (r : R) (i : Fin 3) : Vec3 R :=
  ordinaryMomentRow x u v (d (ordinarySite i))
    (ordinaryHeadEDiv x (d 5) (ordinaryInterior d i) h r)
    (ordinaryHeadODiv x (d (ordinarySite i)) (d 5) (ordinaryInterior d i) h r)

def ordinaryHeadMinorDiv (x u v : R) (d : Fin 6→R) (h : Head4 R) (r : R) : R :=
  det3 (ordinaryHeadRowDiv x u v d h r 0) (ordinaryHeadRowDiv x u v d h r 1)
    (ordinaryHeadRowDiv x u v d h r 2)

theorem ordinaryHeadEDiv_pays (x a5 : R) (as : List R) (h : Head4 R) (r : R) (fit : h.eval 0=x*r) :
    ordinaryHeadE x a5 as h=x*ordinaryHeadEDiv x a5 as h r :=
  ordinaryMarkDiv_pays x (a5::as) h.eval r fit

theorem ordinaryHeadODiv_pays (x a a5 : R) (as : List R) (h : Head4 R) (r : R) (fit : h.eval 0=x*r) :
    ordinaryHeadO x a a5 as h=x*ordinaryHeadODiv x a a5 as h r := by
  have hfit : ordinaryHop x h.eval 0=x*(h.eval 1-r):=by
    change x*h.eval 1-h.eval 0=_
    rw [fit]
    ring
  unfold ordinaryHeadO ordinaryHeadODiv
  rw [ordinaryMarkDiv_pays x as (ordinaryHop x h.eval) (h.eval 1-r) hfit]
  ring

theorem ordinaryHeadRowDiv_pays (x u v : R) (d : Fin 6→R) (h : Head4 R) (r : R)
    (i : Fin 3) (fit : h.eval 0=x*r) :
    ordinaryHeadRow x u v d h i=Vec3.scale x (ordinaryHeadRowDiv x u v d h r i) := by
  unfold ordinaryHeadRow ordinaryHeadRowDiv
  rw [ordinaryHeadEDiv_pays _ _ _ _ _ fit,ordinaryHeadODiv_pays _ _ _ _ _ _ fit,
    ordinaryMomentRow_scale]

theorem ordinaryHeadMinorDiv_pays (x u v : R) (d : Fin 6→R) (h : Head4 R) (r : R)
    (fit : h.eval 0=x*r) :
    ordinaryHeadMinor x u v d h=x^3*ordinaryHeadMinorDiv x u v d h r := by
  unfold ordinaryHeadMinor ordinaryHeadMinorDiv
  rw [ordinaryHeadRowDiv_pays x u v d h r 0 fit,ordinaryHeadRowDiv_pays x u v d h r 1 fit,
    ordinaryHeadRowDiv_pays x u v d h r 2 fit,det3_scale_rows]
  ring

theorem ordinaryHeadEDiv_map (f : R→+*S) (x a5 : R) (as : List R) (h : Head4 R) (r : R) :
    f (ordinaryHeadEDiv x a5 as h r)=
      ordinaryHeadEDiv (f x) (f a5) (as.map f) (h.map f) (f r) := by
  simp only [ordinaryHeadEDiv,ordinaryMarkDiv_map,List.map_cons,Head4.map_eval]

theorem ordinaryHeadODiv_map (f : R→+*S) (x a a5 : R) (as : List R) (h : Head4 R) (r : R) :
    f (ordinaryHeadODiv x a a5 as h r)=
      ordinaryHeadODiv (f x) (f a) (f a5) (as.map f) (h.map f) (f r) := by
  simp only [ordinaryHeadODiv,ordinaryMarkDiv_map,ordinaryHop,map_mul,map_sub,Head4.map_eval]
  rfl

theorem ordinaryHeadRowDiv_map (f : R→+*S) (x u v : R) (d : Fin 6→R) (h : Head4 R) (r : R) (i : Fin 3) :
    (ordinaryHeadRowDiv x u v d h r i).map f=
      ordinaryHeadRowDiv (f x) (f u) (f v) (fun j=>f (d j)) (h.map f) (f r) i := by
  simp only [ordinaryHeadRowDiv,ordinaryMomentRow_map,ordinaryHeadEDiv_map,
    ordinaryHeadODiv_map,ordinaryInterior_map]

theorem ordinaryHeadMinorDiv_map (f : R→+*S) (x u v : R) (d : Fin 6→R) (h : Head4 R) (r : R) :
    f (ordinaryHeadMinorDiv x u v d h r)=ordinaryHeadMinorDiv (f x) (f u) (f v)
      (fun j=>f (d j)) (h.map f) (f r) := by
  simp only [ordinaryHeadMinorDiv,map_det3,ordinaryHeadRowDiv_map]

theorem ordinary_divided_head_reduction_zero [IsDomain R] (f : R→+*S) (rmap : R→+*Q)
    (injective : Function.Injective f) (x u v : R) (d : Fin 6→R) (h : Head4 R) (r : R) (k : S)
    (normalized : scaleHead k (signedHead (f x) (f v))=h.map f)
    (van : ordinaryDeckMinor (f x) (f u) (f v) (fun j=>f (d j))=0)
    (nx : x≠0) (fit : h.eval 0=x*r) :
    ordinaryHeadMinorDiv (rmap x) (rmap u) (rmap v) (fun j=>rmap (d j)) (h.map rmap) (rmap r)=0 := by
  have z : ordinaryHeadMinor x u v d h=0:=by
    apply injective
    rw [ordinaryHeadMinor_map,←normalized,ordinaryHeadMinor_scale,ordinaryHeadMinor_signed,van,mul_zero,map_zero]
  rw [ordinaryHeadMinorDiv_pays x u v d h r fit] at z
  have e:=congrArg rmap ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 3 nx))
  rw [ordinaryHeadMinorDiv_map,map_zero] at e
  exact e

theorem ordinaryMarkDiv_hop_zero (as : List R) (h : ℕ→R) (r : R) :
    ordinaryMarkDiv 0 as (ordinaryHop 0 h) (h 1-r)=
      ordinaryMarkFlow 0 as h 1-ordinaryMarkDiv 0 as h r := by
  induction as with
  | nil=>rfl
  | cons a as ih=>
    change ordinaryMarkFlow 0 as (ordinaryHop 0 h) 1-a*ordinaryMarkDiv 0 as (ordinaryHop 0 h) (h 1-r)=
      ordinaryMarkFlow 0 (a::as) h 1-(ordinaryMarkFlow 0 as h 1-a*ordinaryMarkDiv 0 as h r)
    rw [ih]
    simp only [ordinaryMarkFlow_zero,List.map_cons,List.prod_cons,ordinaryHop,zero_mul,zero_sub]
    ring

theorem ordinary_divided_head_at_last_one (a : R) (as : List R) (h : Head4 R) (r : R) :
    ordinaryHeadODiv 0 a 1 as h r=ordinaryHeadEDiv 0 1 as h r*(a-1) := by
  unfold ordinaryHeadODiv ordinaryHeadEDiv
  rw [ordinaryMarkDiv_hop_zero]
  simp only [ordinaryMarkDiv,one_mul]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
