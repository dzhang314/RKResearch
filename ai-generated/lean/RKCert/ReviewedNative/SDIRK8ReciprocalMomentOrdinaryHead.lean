module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryDeck
import Mathlib.Tactic.Ring

@[expose] public section

/-! The ordinary incidence accepts a common normalized signed head.
The determinant is cubic in that head and its zero transports to
any integral lift. This is shared by the one and zero centers. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R S Q : Type*} [CommRing R] [CommRing S] [CommRing Q]

theorem scaleHead_eval (k : R) (h : Head4 R) (j : ℕ) :
    (scaleHead k h).eval j=k*h.eval j := by
  simp only [scaleHead,Head4.eval]
  ring

theorem ordinaryMarkFlow_scale (x k : R) (as : List R) (h : ℕ→R) (j : ℕ) :
    ordinaryMarkFlow x as (fun i=>k*h i) j=k*ordinaryMarkFlow x as h j := by
  induction as generalizing j with
  | nil=>rfl
  | cons a as ih=>
    simp only [ordinaryMarkFlow]
    rw [ih,ih]
    ring

def ordinaryHeadE (x a5 : R) (as : List R) (h : Head4 R) : R :=
  ordinaryMarkFlow x (a5::as) h.eval 0

def ordinaryHeadO (x a a5 : R) (as : List R) (h : Head4 R) : R :=
  (a-a5)*ordinaryMarkFlow x as (ordinaryHop x h.eval) 0

def ordinaryHeadRow (x u v : R) (d : Fin 6→R) (h : Head4 R) (i : Fin 3) : Vec3 R :=
  ordinaryMomentRow x u v (d (ordinarySite i))
    (ordinaryHeadE x (d 5) (ordinaryInterior d i) h)
    (ordinaryHeadO x (d (ordinarySite i)) (d 5) (ordinaryInterior d i) h)

def ordinaryHeadMinor (x u v : R) (d : Fin 6→R) (h : Head4 R) : R :=
  det3 (ordinaryHeadRow x u v d h 0) (ordinaryHeadRow x u v d h 1) (ordinaryHeadRow x u v d h 2)

theorem ordinaryHeadE_map (f : R→+*S) (x a5 : R) (as : List R) (h : Head4 R) :
    f (ordinaryHeadE x a5 as h)=ordinaryHeadE (f x) (f a5) (as.map f) (h.map f) := by
  simp only [ordinaryHeadE,ordinaryMarkFlow_map,List.map_cons,Head4.map_eval]

theorem ordinaryHeadO_map (f : R→+*S) (x a a5 : R) (as : List R) (h : Head4 R) :
    f (ordinaryHeadO x a a5 as h)=ordinaryHeadO (f x) (f a) (f a5) (as.map f) (h.map f) := by
  simp only [ordinaryHeadO,map_sub,map_mul,ordinaryMarkFlow_map,ordinaryHop,Head4.map_eval]
  rfl

theorem ordinaryHeadRow_map (f : R→+*S) (x u v : R) (d : Fin 6→R) (h : Head4 R) (i : Fin 3) :
    (ordinaryHeadRow x u v d h i).map f=
      ordinaryHeadRow (f x) (f u) (f v) (fun j=>f (d j)) (h.map f) i := by
  simp only [ordinaryHeadRow,ordinaryMomentRow_map,ordinaryHeadE_map,ordinaryHeadO_map,ordinaryInterior_map]

theorem ordinaryHeadMinor_map (f : R→+*S) (x u v : R) (d : Fin 6→R) (h : Head4 R) :
    f (ordinaryHeadMinor x u v d h)=ordinaryHeadMinor (f x) (f u) (f v) (fun j=>f (d j)) (h.map f) := by
  simp only [ordinaryHeadMinor,map_det3,ordinaryHeadRow_map]

theorem ordinaryHeadE_scale (x a5 k : R) (as : List R) (h : Head4 R) :
    ordinaryHeadE x a5 as (scaleHead k h)=k*ordinaryHeadE x a5 as h := by
  unfold ordinaryHeadE
  rw [show (scaleHead k h).eval=(fun j=>k*h.eval j) from funext (scaleHead_eval k h)]
  exact ordinaryMarkFlow_scale x k (a5::as) h.eval 0

theorem ordinaryHeadO_scale (x a a5 k : R) (as : List R) (h : Head4 R) :
    ordinaryHeadO x a a5 as (scaleHead k h)=k*ordinaryHeadO x a a5 as h := by
  have hop : ordinaryHop x (scaleHead k h).eval=(fun j=>k*ordinaryHop x h.eval j):=by
    funext j
    simp only [ordinaryHop,scaleHead_eval]
    ring
  unfold ordinaryHeadO
  rw [hop,ordinaryMarkFlow_scale]
  ring

theorem ordinaryHeadRow_scale (x u v k : R) (d : Fin 6→R) (h : Head4 R) (i : Fin 3) :
    ordinaryHeadRow x u v d (scaleHead k h) i=Vec3.scale k (ordinaryHeadRow x u v d h i) := by
  unfold ordinaryHeadRow
  rw [ordinaryHeadE_scale,ordinaryHeadO_scale,ordinaryMomentRow_scale]

theorem ordinaryHeadMinor_scale (x u v k : R) (d : Fin 6→R) (h : Head4 R) :
    ordinaryHeadMinor x u v d (scaleHead k h)=k^3*ordinaryHeadMinor x u v d h := by
  unfold ordinaryHeadMinor
  rw [ordinaryHeadRow_scale,ordinaryHeadRow_scale,ordinaryHeadRow_scale,det3_scale_rows]
  ring

theorem ordinaryHeadMinor_signed (x u v : R) (d : Fin 6→R) :
    ordinaryHeadMinor x u v d (signedHead x v)=ordinaryDeckMinor x u v d := rfl

theorem ordinary_head_normalization_zero (f : R→+*S) (r : R→+*Q)
    (injective : Function.Injective f) (x u v : R) (d : Fin 6→R) (h : Head4 R) (k : S)
    (normalized : scaleHead k (signedHead (f x) (f v))=h.map f)
    (van : ordinaryDeckMinor (f x) (f u) (f v) (fun j=>f (d j))=0) :
    ordinaryHeadMinor (r x) (r u) (r v) (fun j=>r (d j)) (h.map r)=0 := by
  have z : ordinaryHeadMinor x u v d h=0:=by
    apply injective
    rw [ordinaryHeadMinor_map,←normalized,ordinaryHeadMinor_scale,ordinaryHeadMinor_signed,van,mul_zero,map_zero]
  have e:=congrArg r z
  rw [ordinaryHeadMinor_map,map_zero] at e
  exact e

def ordinaryHeadLeadingScale (as : List R) (h : Head4 R) : R :=
  -(as.map fun a=> -a).prod*h.eval 0

theorem ordinary_head_at_zero (a a5 : R) (as : List R) (h : Head4 R) :
    ordinaryHeadE 0 a5 as h=ordinaryHeadLeadingScale as h*a5 ∧
    ordinaryHeadO 0 a a5 as h=ordinaryHeadLeadingScale as h*(a-a5) := by
  constructor
  · simp only [ordinaryHeadE,ordinaryMarkFlow_zero,List.map_cons,List.prod_cons,ordinaryHeadLeadingScale]
    ring
  · simp only [ordinaryHeadO,ordinaryMarkFlow_zero,ordinaryHop,ordinaryHeadLeadingScale]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
