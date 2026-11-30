module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadAllLiveEarlyClasses

open Lean.Grind

def profileDet {K : Type} [CommRing K] (a b c x y z : K) : K :=
  (b-a)*(z-x)-(c-a)*(y-x)

theorem quadraticProfileDet {K : Type} [CommRing K]
    (a b c x y z kap P : K)
    (ha : kap*x=a*(a-P)) (hb : kap*y=b*(b-P)) (hc : kap*z=c*(c-P)) :
    kap*profileDet a b c x y z=(b-a)*(c-a)*(c-b) := by
  have h1 : kap*(z-x)=(c-a)*(c+a-P) := by grind only
  have h2 : kap*(y-x)=(b-a)*(b+a-P) := by grind only
  calc
    kap*profileDet a b c x y z =
      (b-a)*(kap*(z-x))-(c-a)*(kap*(y-x)) := by unfold profileDet; grind only
    _=(b-a)*((c-a)*(c+a-P))-(c-a)*((b-a)*(b+a-P)) := by rw [h1,h2]
    _=(b-a)*(c-a)*(c-b) := by grind only

theorem twoSideProfileDet {K : Type} [CommRing K]
    (a c x y z : K) :
    profileDet a a c x y z= -(c-a)*(y-x) := by
  unfold profileDet
  grind only

theorem refundTwoCoefficients {K : Type} [CommRing K]
    (a b c x y z s t u : K)
    (ha : s+a*t+x*u=0) (hb : s+b*t+y*u=0) (hc : s+c*t+z*u=0) :
    profileDet a b c x y z*t=0 ∧ profileDet a b c x y z*u=0 := by
  unfold profileDet
  have h1 : (b-a)*t+(y-x)*u=0 := by grind only
  have h2 : (c-a)*t+(z-x)*u=0 := by grind only
  constructor <;> grind only

theorem firstAmplitudeCleared {K : Type} [CommRing K]
    (t u v V : K)
    (ratio : t^3*(2*u-t)*V-u^3*(2*t-u)*v=0) :
    u^3*(2*t-u)*v=t^3*(2*u-t)*V := by
  grind only

end RKResearch.DIRK14.M5HighHeadAllLiveEarlyClasses

#print axioms RKResearch.DIRK14.M5HighHeadAllLiveEarlyClasses.quadraticProfileDet
#print axioms RKResearch.DIRK14.M5HighHeadAllLiveEarlyClasses.refundTwoCoefficients
#print axioms RKResearch.DIRK14.M5HighHeadAllLiveEarlyClasses.firstAmplitudeCleared
