module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.GenericMatched

open Lean.Grind

/-- Exact anchored grade-eight output, retaining the actual scalar
    leakage coefficient until the earlier clean zero pays it. -/
theorem anchoredCleanAdvance {K : Type} [CommRing K]
    (h j i0 i1 u0 u1 tau ell Y : K)
    (hzero : i1-tau*i0+ell*h=0)
    (hout : Y=u1-tau*u0+ell*j) :
    h*Y=(h*u1-i1*j)-tau*(h*u0-i0*j) := by grind only

/-- A true two-line scalar leak with one zero lies in the anchored
    Jacobi line, without a choice of subtraction sign or gauge. -/
theorem anchoredTwoLeaks {K : Type} [CommRing K]
    (a b h8a h9a h8x h9x : K) (ha : a*h8a+b*h9a=0) :
    h8a*(a*h8x+b*h9x)=b*(h8a*h9x-h9a*h8x) := by grind only

/-- The bare commutator at a first active physical input pays its
    real diagonal without division by any moving probe value. -/
theorem firstActiveZeroDiag {K : Type} [Field K]
    (d x : K) (hx : x ≠ 0) (hc : -(d*d*x)=0) : d=0 := by
  have ux : x*x⁻¹=1 := Field.mul_inv_cancel hx
  have hd2 : d*d=0 := by
    have h0 : d*d*x=0 := by grind only
    calc
      d*d = (d*d*x)*x⁻¹ := by grind only
      _ = 0 := by rw [h0]; grind only
  by_cases h : d=0
  · exact h
  · have u : d*d⁻¹=1 := Field.mul_inv_cancel h
    calc
      d=(d*d)*d⁻¹ := by grind only
      _=0 := by rw [hd2]; grind only

/-- Homogeneous fifth-degree pole polynomial; also applies to the
    two paired limiting branches used in the resultant degree proof. -/
theorem pairedPoleClearing {K : Type} [CommRing K]
    (q0 q1 q2 q3 q4 q5 n d t : K) (hn : n=t*d)
    (hq : q0+q1*t+q2*t^2+q3*t^3+q4*t^4+q5*t^5=0) :
    q0*d^5+q1*n*d^4+q2*n^2*d^3+q3*n^3*d^2+q4*n^4*d+q5*n^5=0 := by
  rw [hn]
  calc
    _ = (q0+q1*t+q2*t^2+q3*t^3+q4*t^4+q5*t^5)*d^5 := by grind only
    _ = 0 := by rw [hq]; grind only

/-- Swapping the first two chronological contacts negates both
    homogeneous pole coordinates. -/
theorem swapFirstTwo {K : Type} [CommRing K]
    (a b r s : K) :
    b^3*(b-2*a)*s + a^3*(2*b-a)*r
        = -(a^3*(a-2*b)*r + b^3*(2*a-b)*s) ∧
    a*(b^3*(b-2*a)*s) + b*(a^3*(2*b-a)*r)
        = -(b*(a^3*(a-2*b)*r) + a*(b^3*(2*a-b)*s)) := by grind only

end RKResearch.DIRK14.M5.GenericMatched

#print axioms RKResearch.DIRK14.M5.GenericMatched.anchoredCleanAdvance
#print axioms RKResearch.DIRK14.M5.GenericMatched.anchoredTwoLeaks
#print axioms RKResearch.DIRK14.M5.GenericMatched.firstActiveZeroDiag
#print axioms RKResearch.DIRK14.M5.GenericMatched.pairedPoleClearing
#print axioms RKResearch.DIRK14.M5.GenericMatched.swapFirstTwo
