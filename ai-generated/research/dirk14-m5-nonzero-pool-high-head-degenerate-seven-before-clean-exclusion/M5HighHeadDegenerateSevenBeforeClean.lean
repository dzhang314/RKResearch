module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegenerateSevenBeforeClean

open Lean.Grind

theorem repeatedValuesKillHead {K : Type} [Field K]
    (s v w t : K) (hne : v≠w)
    (hv : s+v*t=0) (hw : s+w*t=0) :
    t=0 := by
  have diff : v-w≠0 := by
    intro h
    exact hne (by grind only)
  have p : t*(v-w)=0 := by grind only
  have inv : (v-w)*(v-w)⁻¹=1 := Field.mul_inv_cancel diff
  calc
    t=(t*(v-w))*(v-w)⁻¹ := by grind only
    _=0 := by rw [p]; grind only

theorem affineMinor {K : Type} [CommRing K]
    (r s t a b c x y z k m : K)
    (ha : x=(k+m*r)*a)
    (hb : y=(k+m*s)*b)
    (hc : z=(k+m*t)*c) :
    a*b*(s-r)*z+b*c*(t-s)*x+c*a*(r-t)*y=0 := by
  rw [ha,hb,hc]
  grind only

theorem commonPencilLineAtOmittedRoot {K : Type} [CommRing K]
    (jk H he k s q JG g U : K)
    (h : jk+he*H=k*s) (e : jk=JG+U)
    (old : JG=q*H) (refund : he= -q+g) :
    U+g*H=k*s := by
  grind only

end RKResearch.DIRK14.M5HighHeadDegenerateSevenBeforeClean

#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSevenBeforeClean.repeatedValuesKillHead
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSevenBeforeClean.affineMinor
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSevenBeforeClean.commonPencilLineAtOmittedRoot
