module

public import Init

/-! Exact coefficient identities in the causal one-color grading of
the saturated ten-row mixed high chart. The indexed tableau adapter
and finite projected/row census are distinct from this module. -/

@[expose] public section
namespace RKCert.ERK10MixedEightCalibration

open Lean
variable {F : Type} [Grind.CommRing F]
set_option maxHeartbeats 0

theorem firstVPrimitiveCalibration (a b w m u v g j : F)
    (hm : 2*(m-u)=b^2*w) (hv : 2*v= -a*m)
    (hg : 3*g=3*a*m-b^3*w) (hj : 4*j=4*a^2*m-b^4*w)
    (hU : (b-a)*u=0) :
    3*a*g-2*a^2*u-(4*b-6*a)*v=0 ∧
    4*a*j-2*a^3*u-4*(b^2-2*a^2)*v=0 := by
  constructor
  · calc
      3*a*g-2*a^2*u-(4*b-6*a)*v
          = a*(3*g)-2*a^2*u-(2*b-3*a)*(2*v) := by grind only
      _ = a*(3*a*m-b^3*w)-2*a^2*u-(2*b-3*a)*(-a*m) := by rw [hg,hv]
      _ = a*b*(2*(m-u)-b^2*w)+2*a*((b-a)*u) := by grind only
      _ = 0 := by rw [hm,hU]; grind only
  · calc
      4*a*j-2*a^3*u-4*(b^2-2*a^2)*v
          = a*(4*j)-2*a^3*u-2*(b^2-2*a^2)*(2*v) := by grind only
      _ = a*(4*a^2*m-b^4*w)-2*a^3*u-2*(b^2-2*a^2)*(-a*m) := by rw [hj,hv]
      _ = a*b^2*(2*(m-u)-b^2*w)+2*a*(b+a)*((b-a)*u) := by grind only
      _ = 0 := by rw [hm,hU]; grind only

/-- Relates the first two pooled primitive offsets without division.
Here a is the update site's reflected clock and b the true first V site. -/
theorem projectedOffsetRatio (a b xi theta beta T1 T2 : F)
    (hx : 2*xi= -a^2*theta) (hb : 3*a*beta=4*b-6*a)
    (h1 : T1= -theta*a) (h2 : T2=beta*xi-theta*a^2) :
    2*a*(3*T2-2*b*T1)=0 := by
  calc
    2*a*(3*T2-2*b*T1) =
        (3*a*beta)*(2*xi)-6*theta*a^3+4*a^2*b*theta := by
      rw [h1,h2]
      grind only
    _ = 0 := by rw [hb,hx]; grind only

/-- Once the fourth offset is known, its intercept at the first V
site agrees with the latest scored projected column. -/
theorem projectedFourthIntercept (a b xi theta scale T1 t : F)
    (hx : 2*xi= -a^2*theta) (hs : a*scale=b^2-2*a^2)
    (h1 : T1= -theta*a) (h : t=xi*scale-theta*a^3) :
    a*(2*t-T1*b^2)=0 := by
  calc
    a*(2*t-T1*b^2) =
        (2*xi)*(a*scale)-2*a^4*theta+a^2*theta*b^2 := by
      rw [h1,h]
      grind only
    _ = 0 := by rw [hx,hs]; grind only

end RKCert.ERK10MixedEightCalibration

#print axioms RKCert.ERK10MixedEightCalibration.firstVPrimitiveCalibration
#print axioms RKCert.ERK10MixedEightCalibration.projectedOffsetRatio
#print axioms RKCert.ERK10MixedEightCalibration.projectedFourthIntercept
