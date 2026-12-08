module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHomogeneousDeck
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact homogeneous physical transfer. No fitted denominator is
inverted: the original affine read and each pair cross-product suffice.
The two omitted beta factors are cancelled only at the field endpoint. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R : Type*} [CommRing R]

theorem homHead_affine (g x v : R) (hx : x*g=1) :
    homHead g v=scaleHead (g^2) (signedHead x v) := by
  apply Head4.eq_fields
  · simp only [homHead,scaleHead,signedHead]
    ring
  · simp only [homHead,scaleHead,signedHead]
    linear_combination 2*g*v*(2*v-1)*(v-2)*hx
  · simp only [homHead,scaleHead,signedHead]
    linear_combination -2*(v-1)^2*(v-2)*(x*g+1)*hx
  · simp [homHead,scaleHead,signedHead]

theorem homHop_affine (g x v : R) (hx : x*g=1) :
    homHop g (homHead g v).eval=fun j=>g^3*ordinaryHop x (signedHead x v).eval j := by
  funext j
  rw [homHead_affine g x v hx]
  simp only [homHop,ordinaryHop,scaleHead_eval]
  linear_combination -g^2*(signedHead x v).eval (j+1)*hx

theorem homMarkFlow_affine {ι : Type*} (g x k : R) (p : ι→HomPair R) (a : ι→R)
    (hx : x*g=1) (actual : ∀i,(p i).1=g*(p i).2*a i)
    (L : List ι) (h : ℕ→R) (j : ℕ) :
    homMarkFlow (L.map p) (fun j=>k*h j) j=
      k*(L.map fun i=>g*(p i).2).prod*ordinaryMarkFlow x (L.map a) h j := by
  induction L generalizing j with
  | nil=>simp [homMarkFlow,ordinaryMarkFlow]
  | cons i L ih=>
    simp only [List.map_cons,List.prod_cons,homMarkFlow,ordinaryMarkFlow,ih,actual]
    linear_combination -((j+1:ℕ):R)*(p i).2*k*(L.map fun i=>g*(p i).2).prod*
      ordinaryMarkFlow x (L.map a) h (j+1)*hx

def homAffineScale (g : R) (p : Fin 6→HomPair R) (i : Fin 3) : R :=
  g^2*((5::ordinaryInteriorIndices i).map fun j=>g*(p j).2).prod

theorem homDeckE_affine (g x v : R) (p : Fin 6→HomPair R) (a : Fin 6→R)
    (hx : x*g=1) (actual : ∀j,(p j).1=g*(p j).2*a j) (i : Fin 3) :
    homDeckE g v p i=homAffineScale g p i*ordinaryDividedE x v (a 5) (ordinaryInterior a i) := by
  have read : (homHead g v).eval=fun j=>g^2*(signedHead x v).eval j := by
    funext j
    rw [homHead_affine g x v hx,scaleHead_eval]
  simpa only [homDeckE,read,homAffineScale,ordinaryDividedE,ordinaryInterior,List.map_cons] using
    (homMarkFlow_affine g x (g^2) p a hx actual (5::ordinaryInteriorIndices i)
      (signedHead x v).eval 0)

theorem homDeckO_affine (g x v : R) (p : Fin 6→HomPair R) (a : Fin 6→R)
    (hx : x*g=1) (actual : ∀j,(p j).1=g*(p j).2*a j) (i : Fin 3) :
    homDeckO g v p i=homAffineScale g p i*(g*(p (ordinarySite i)).2)*
      ordinaryDividedO x v (a (ordinarySite i)) (a 5) (ordinaryInterior a i) := by
  rw [homDeckO,homHop_affine g x v hx,homMarkFlow_affine g x (g^3) p a hx actual]
  simp only [actual,homAffineScale,ordinaryDividedO,ordinaryInterior,List.map_cons,List.prod_cons]
  ring

def rearColumnScale (b : R) (w : Vec3 R) : Vec3 R := ⟨w.u,b*w.v,b*w.w⟩

theorem det3_rear_column_scale (b : R) (A B C : Vec3 R) :
    det3 (rearColumnScale b A) (rearColumnScale b B) (rearColumnScale b C)=
      b^2*det3 A B C := by
  simp only [rearColumnScale,det3]
  ring

theorem homMomentRow_affine (u v q k x a E O : R) :
    rearColumnScale (momentBeta v)
      (homMomentRow u v q (q*a) (q*(x-a)) (k*E) (k*q*O))=
      Vec3.scale (k*q^4) (ordinaryMomentRow x u v a E O) := by
  apply Vec3.eq_fields
  all_goals simp only [rearColumnScale,homMomentRow,ordinaryMomentRow,Vec3.scale,
    homForwardPoly,homRearN,ordinaryForwardPoly,momentBE,momentZE,momentRearD,momentRearT,momentRearP]
  all_goals ring

theorem homDeckRow_affine (g x u v : R) (p : Fin 6→HomPair R) (a : Fin 6→R)
    (hx : x*g=1) (actual : ∀j,(p j).1=g*(p j).2*a j) (i : Fin 3) :
    rearColumnScale (momentBeta v) (homDeckRow g u v p i)=
      Vec3.scale (homAffineScale g p i*(g*(p (ordinarySite i)).2)^4)
        (ordinaryDeckRow x u v a i) := by
  have y : (p (ordinarySite i)).2-(p (ordinarySite i)).1=
      (g*(p (ordinarySite i)).2)*(x-a (ordinarySite i)) := by
    rw [actual]
    linear_combination -(p (ordinarySite i)).2*hx
  rw [homDeckRow,homDeckE_affine g x v p a hx actual,
    homDeckO_affine g x v p a hx actual,y,actual]
  exact homMomentRow_affine _ _ _ _ _ _ _ _

def homAffineRowScale (g : R) (p : Fin 6→HomPair R) (i : Fin 3) : R :=
  homAffineScale g p i*(g*(p (ordinarySite i)).2)^4

theorem homDeckMinor_affine (g x u v : R) (p : Fin 6→HomPair R) (a : Fin 6→R)
    (hx : x*g=1) (actual : ∀j,(p j).1=g*(p j).2*a j) :
    momentBeta v^2*homDeckMinor g u v p=
      homAffineRowScale g p 0*homAffineRowScale g p 1*homAffineRowScale g p 2*
      ordinaryDeckMinor x u v a := by
  unfold homDeckMinor ordinaryDeckMinor homAffineRowScale
  rw [←det3_rear_column_scale,homDeckRow_affine g x u v p a hx actual,
    homDeckRow_affine g x u v p a hx actual,homDeckRow_affine g x u v p a hx actual,
    det3_scale_rows]

theorem homDeckMinor_zero [IsDomain R] (g x u v : R) (p : Fin 6→HomPair R) (a : Fin 6→R)
    (hx : x*g=1) (actual : ∀j,(p j).1=g*(p j).2*a j)
    (beta_live : momentBeta v≠0) (van : ordinaryDeckMinor x u v a=0) :
    homDeckMinor g u v p=0 := by
  have e:=homDeckMinor_affine g x u v p a hx actual
  rw [van,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ beta_live)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
