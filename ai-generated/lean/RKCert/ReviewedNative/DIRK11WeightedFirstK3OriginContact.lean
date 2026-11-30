module

/-! The literal 1/9 Radau tap and cleared origin-clock calibration. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3OriginContact
open Lean.Grind
variable {R : Type} [CommRing R]

/-- At the actual first pure forward row, the anchored three possible
clock donors have the forced normalized Radau numbers. The degree-two
cardinal read fixes the actual weight at the origin. -/
theorem anchored_origin_weight
    (x y w u v half : R)
    (h0 : w+u+v=1) (h1 : 2*(u*x+v*y)=1) (h2 : 3*(u*x^2+v*y^2)=1)
    (hxy : 10*x*y=3) (hs : 5*(x+y)=6) (hh : 2*half=1) :
    9*w=1 := by
  have hp : 60*w*x*y=20-30*(x+y)+60*x*y := by
    calc
      _ = 60*(x*y*(w+u+v)-(x+y)*(u*x+v*y)+(u*x^2+v*y^2)) := by
        clear h0 h1 h2 hxy hs hh
        grind
      _ = 60*x*y*(w+u+v)-30*(x+y)*(2*(u*x+v*y))+20*(3*(u*x^2+v*y^2)) := by
        clear h0 h1 h2 hxy hs hh
        grind
      _ = _ := by rw [h0,h1,h2]; grind
  clear h0 h1 h2
  have hm : 18*w=2 := by
    calc
      _=6*w*(10*x*y) := by
        rw [hxy]
        clear hxy hs hh hp
        grind
      _=60*w*x*y := by
        clear hxy hs hh hp
        grind
      _=20-30*(x+y)+60*x*y := hp
      _=20-6*(5*(x+y))+6*(10*x*y) := by
        clear hxy hs hh hp
        grind
      _=2 := by
        rw [hs,hxy]
        clear hxy hs hh hp
        grind
  clear hxy hs hp
  calc
    _=(2*half)*(9*w) := by rw [hh]; clear hh hm; grind
    _=half*(18*w) := by clear hh hm; grind
    _=2*half := by rw [hm]; clear hh hm; grind
    _=1 := hh

/-- The true origin row and the two ordinary cardinal weights exactly
calibrate epsilon on a putative origin-clock contact, without any
inversion of the physical endpoint weight. -/
theorem cleared_origin_calibration
    (o a z d U Q J tap ka w0 l0 eps : R)
    (ht : 9*tap=o-a)
    (hk : (a-o)*ka=z*U)
    (hw : w0*Q=z^2*(U-(o-a)*d))
    (hl : l0*Q=z*J*U)
    (hr : tap*ka+w0*d=eps*l0) :
    9*eps*z*J*U=-z*U*Q+9*z^2*d*(U-(o-a)*d) := by
  have hh : (o-a)*ka=-(z*U) := by grind
  calc
    _=9*eps*(l0*Q) := by rw [hl]; grind
    _=9*(eps*l0)*Q := by grind
    _=9*(tap*ka+w0*d)*Q := by rw [hr]
    _=(9*tap)*ka*Q+9*(w0*Q)*d := by
        clear ht hk hw hl hr hh
        grind
    _=_ := by rw [ht,hw,hh]; grind

end RKResearch.DIRK11WeightedFirstK3OriginContact
#print axioms RKResearch.DIRK11WeightedFirstK3OriginContact.anchored_origin_weight
#print axioms RKResearch.DIRK11WeightedFirstK3OriginContact.cleared_origin_calibration
