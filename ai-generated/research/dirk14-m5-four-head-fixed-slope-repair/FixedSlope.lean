module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.FixedSlope

open Lean.Grind

/-- The homogeneous polynomial contact retains the actual root relation,
    even before any cancellation of the scalar denominator. -/
theorem homogeneousPoleFive {K : Type} [CommRing K]
    (q0 q1 q2 q3 q4 q5 n d t : K)
    (hn : n=t*d)
    (hq : q0+q1*t+q2*t^2+q3*t^3+q4*t^4+q5*t^5=0) :
    q0*d^5+q1*n*d^4+q2*n^2*d^3+q3*n^3*d^2+q4*n^4*d+q5*n^5=0 := by
  rw [hn]
  calc
    _ = (q0+q1*t+q2*t^2+q3*t^3+q4*t^4+q5*t^5)*d^5 := by grind only
    _ = 0 := by rw [hq]; grind only

/-- At zero intercept, the genuine nodal relation fixes both surviving
    moments projectively. The first moment cannot be discarded on its own. -/
theorem zeroInterceptScale {K : Type} [Field K]
    (a b m n : K) (ha : a ≠ 0) (h : a*m+b*n=0) :
    ∃ c : K, m=c*b ∧ n=c*(-a) := by
  have hu : a*a⁻¹=1 := Field.mul_inv_cancel ha
  refine ⟨-n*a⁻¹, ?_, ?_⟩
  · calc
      m = (a*m)*a⁻¹ := by grind only
      _ = (-n*a⁻¹)*b := by grind only
  · grind only

end RKResearch.DIRK14.M5.FixedSlope

#print axioms RKResearch.DIRK14.M5.FixedSlope.homogeneousPoleFive
#print axioms RKResearch.DIRK14.M5.FixedSlope.zeroInterceptScale
