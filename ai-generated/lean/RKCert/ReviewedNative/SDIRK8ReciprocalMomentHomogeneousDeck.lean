module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryHead
import Mathlib.Tactic.Ring

@[expose] public section

/-! Division-free homogeneous ordinary incidence. The two rear columns
omit their common beta factor. Arbitrary fitted pairs, including the
zero pair, are allowed. All pair and row scaling laws precede any
valued-field specialization. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R S : Type*} [CommRing R] [CommRing S]

abbrev HomPair (R : Type*) := R × R

def homScalePair (s : R) (p : HomPair R) : HomPair R := (s*p.1,s*p.2)
def homMapPair (f : R→+*S) (p : HomPair R) : HomPair S := (f p.1,f p.2)

def homMarkFlow : List (HomPair R)→(ℕ→R)→ℕ→R
  | [],h,j=>h j
  | p::ps,h,j=>(j+1:ℕ)*p.2*homMarkFlow ps h (j+1)-p.1*homMarkFlow ps h j

def homHead (g v : R) : Head4 R :=
  ⟨2*g^2*v^2*(v-1),-2*g*v*(2*v-1)*(v-2),2*(v-1)^2*(v-2),0⟩

def homHop (g : R) (h : ℕ→R) (j : ℕ) := h (j+1)-g*h j

def homDeckE (g v : R) (p : Fin 6→HomPair R) (i : Fin 3) : R :=
  homMarkFlow ((5::ordinaryInteriorIndices i).map p) (homHead g v).eval 0

def homDeckO (g v : R) (p : Fin 6→HomPair R) (i : Fin 3) : R :=
  ((p (ordinarySite i)).1*(p 5).2-(p (ordinarySite i)).2*(p 5).1)*
    homMarkFlow ((ordinaryInteriorIndices i).map p) (homHop g (homHead g v).eval) 0

def homForwardPoly (u q n : R) :=
  -6*(1+u)*q^3+30*q^2*n+(15*u-42)*q*n^2+(10-4*u)*n^3

def homRearN (v q y : R) :=
  -6*momentS0 v*q^3+6*(momentS0 v-momentS1 v)*q^2*y+
  (3*momentS1 v-6*momentS2 v)*q*y^2+2*momentS2 v*y^3

def homMomentRow (u v q n y E O : R) : Vec3 R :=
  let B:=6*momentBeta v*momentFeed v*O-momentRearD v q y*E
  let Z:=6*momentRearT v q y*O-homRearN v q y*E
  ⟨homForwardPoly u q n*B,(2+4*u)*q*Z,(2+4*u)*y*Z⟩

def homDeckRow (g u v : R) (p : Fin 6→HomPair R) (i : Fin 3) : Vec3 R :=
  let a:=p (ordinarySite i)
  homMomentRow u v (g*a.2) a.1 (a.2-a.1) (homDeckE g v p i) (homDeckO g v p i)

def homDeckMinor (g u v : R) (p : Fin 6→HomPair R) : R :=
  det3 (homDeckRow g u v p 0) (homDeckRow g u v p 1) (homDeckRow g u v p 2)

theorem homMarkFlow_map (f : R→+*S) (ps : List (HomPair R)) (h : ℕ→R) (j : ℕ) :
    f (homMarkFlow ps h j)=homMarkFlow (ps.map (homMapPair f)) (fun k=>f (h k)) j := by
  induction ps generalizing j with
  | nil=>rfl
  | cons p ps ih=>
    simp only [homMarkFlow,List.map_cons,homMapPair,map_natCast,map_mul,map_sub,ih]

theorem homHead_map (f : R→+*S) (g v : R) :
    (homHead g v).map f=homHead (f g) (f v) := by
  apply Head4.eq_fields
  all_goals simp [homHead,Head4.map,map_ofNat]

theorem homDeckE_map (f : R→+*S) (g v : R) (p : Fin 6→HomPair R) (i : Fin 3) :
    f (homDeckE g v p i)=homDeckE (f g) (f v) (fun k=>homMapPair f (p k)) i := by
  simp only [homDeckE,homMarkFlow_map,List.map_map,Function.comp_def,Head4.map_eval,homHead_map]

theorem homDeckO_map (f : R→+*S) (g v : R) (p : Fin 6→HomPair R) (i : Fin 3) :
    f (homDeckO g v p i)=homDeckO (f g) (f v) (fun k=>homMapPair f (p k)) i := by
  simp only [homDeckO,homMarkFlow_map,List.map_map,Function.comp_def,homMapPair,
    map_mul,map_sub,homHop,Head4.map_eval,homHead_map]
  rfl

theorem homMomentRow_map (f : R→+*S) (u v q n y E O : R) :
    (homMomentRow u v q n y E O).map f=
      homMomentRow (f u) (f v) (f q) (f n) (f y) (f E) (f O) := by
  apply Vec3.eq_fields
  all_goals simp [homMomentRow,Vec3.map,homForwardPoly,homRearN,momentRearD,momentRearT,
    momentBeta,momentFeed,momentS0,momentS1,momentS2,map_ofNat]

theorem homDeckRow_map (f : R→+*S) (g u v : R) (p : Fin 6→HomPair R) (i : Fin 3) :
    (homDeckRow g u v p i).map f=
      homDeckRow (f g) (f u) (f v) (fun k=>homMapPair f (p k)) i := by
  simp only [homDeckRow,homMomentRow_map,map_mul,map_sub,homMapPair,homDeckE_map,homDeckO_map]

theorem homDeckMinor_map (f : R→+*S) (g u v : R) (p : Fin 6→HomPair R) :
    f (homDeckMinor g u v p)=homDeckMinor (f g) (f u) (f v) (fun k=>homMapPair f (p k)) := by
  simp only [homDeckMinor,map_det3,homDeckRow_map]

theorem homMarkFlow_pair_scale {ι : Type*} (p : ι→HomPair R) (s : ι→R)
    (L : List ι) (h : ℕ→R) (j : ℕ) :
    homMarkFlow (L.map fun i=>homScalePair (s i) (p i)) h j=
      (L.map s).prod*homMarkFlow (L.map p) h j := by
  induction L generalizing j with
  | nil=>simp [homMarkFlow]
  | cons i L ih=>
    simp only [List.map_cons,List.prod_cons,homMarkFlow]
    rw [ih (j+1),ih j]
    simp only [homScalePair]
    ring

def homOtherScale (s : Fin 6→R) (i : Fin 3) : R :=
  ((5::ordinaryInteriorIndices i).map s).prod

theorem homDeckE_pair_scale (g v : R) (p : Fin 6→HomPair R) (s : Fin 6→R) (i : Fin 3) :
    homDeckE g v (fun j=>homScalePair (s j) (p j)) i=
      homOtherScale s i*homDeckE g v p i :=
  homMarkFlow_pair_scale p s (5::ordinaryInteriorIndices i) (homHead g v).eval 0

theorem homDeckO_pair_scale (g v : R) (p : Fin 6→HomPair R) (s : Fin 6→R) (i : Fin 3) :
    homDeckO g v (fun j=>homScalePair (s j) (p j)) i=
      homOtherScale s i*s (ordinarySite i)*homDeckO g v p i := by
  unfold homDeckO
  rw [homMarkFlow_pair_scale p s (ordinaryInteriorIndices i)]
  simp only [homScalePair,homOtherScale,List.map_cons,List.prod_cons]
  ring

theorem homMomentRow_pair_scale (u v q n y E O s k : R) :
    homMomentRow u v (s*q) (s*n) (s*y) (k*E) (k*s*O)=
      Vec3.scale (k*s^4) (homMomentRow u v q n y E O) := by
  apply Vec3.eq_fields
  all_goals simp only [homMomentRow,Vec3.scale,homForwardPoly,homRearN,momentRearD,momentRearT]
  all_goals ring

def homRowScale (s : Fin 6→R) (i : Fin 3) : R :=
  homOtherScale s i*s (ordinarySite i)^4

theorem homDeckRow_pair_scale (g u v : R) (p : Fin 6→HomPair R) (s : Fin 6→R) (i : Fin 3) :
    homDeckRow g u v (fun j=>homScalePair (s j) (p j)) i=
      Vec3.scale (homRowScale s i) (homDeckRow g u v p i) := by
  unfold homDeckRow
  rw [homDeckE_pair_scale,homDeckO_pair_scale]
  simp only [homScalePair,homRowScale]
  rw [show g*(s (ordinarySite i)*(p (ordinarySite i)).2)=
        s (ordinarySite i)*(g*(p (ordinarySite i)).2) by ring,
      show s (ordinarySite i)*(p (ordinarySite i)).2-s (ordinarySite i)*(p (ordinarySite i)).1=
        s (ordinarySite i)*((p (ordinarySite i)).2-(p (ordinarySite i)).1) by ring]
  exact homMomentRow_pair_scale _ _ _ _ _ _ _ _ _

theorem homDeckMinor_pair_scale (g u v : R) (p : Fin 6→HomPair R) (s : Fin 6→R) :
    homDeckMinor g u v (fun j=>homScalePair (s j) (p j))=
      homRowScale s 0*homRowScale s 1*homRowScale s 2*homDeckMinor g u v p := by
  simp only [homDeckMinor,homDeckRow_pair_scale,det3_scale_rows]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
