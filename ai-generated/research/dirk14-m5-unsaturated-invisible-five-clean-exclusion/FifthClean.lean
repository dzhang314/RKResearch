module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.FifthClean

open Lean.Grind

/-- The physical diagonal is recovered from the anchored fifth-cardinal test. -/
theorem physicalFifthDiagonal {K : Type} [Field K]
    (δ A S e a : K) (hn : a ≠ 0) (h : a*δ = a*(A+S*e)) :
    δ = A+S*e := by
  have hu : a*a⁻¹ = 1 := Field.mul_inv_cancel hn
  have ha : a⁻¹*a=1 := by grind only
  have hm := congrArg (fun y : K => a⁻¹*y) h
  calc
    δ = a⁻¹*(a*δ) := by calc
      _ = (a⁻¹*a)*δ := by rw [ha]; grind only
      _ = _ := by grind only
    _ = a⁻¹*(a*(A+S*e)) := hm
    _ = A+S*e := by
      calc
        _ = (a⁻¹*a)*(A+S*e) := by grind only
        _ = _ := by rw [ha]; grind only

/-- Causality reduces all three products at the first active row to scalars. -/
theorem firstActiveSquare {K : Type} [CommRing K] (c δ x : K) :
    c*(δ*x)-δ*(c*x)-δ*(δ*x) = -(δ*δ*x) := by grind only

/-- The true signed read need only vanish when there is a nonzero physical diagonal. -/
theorem diagonalTimesRead {K : Type} [Field K]
    (δ x k t j : K) (hx : x ≠ 0) (hv : t*j = -(δ*δ*x))
    (hr : t*k = 0) : δ*k = 0 := by
  by_cases hd : δ = 0
  · rw [hd]; grind only
  · have ud : δ*δ⁻¹=1 := Field.mul_inv_cancel hd
    have ux : x*x⁻¹=1 := Field.mul_inv_cancel hx
    have ht : t ≠ 0 := by
      intro hn
      have hz : δ*δ*x=0 := by rw [hn] at hv; grind only
      have h1 : 1=(δ*δ*x)*((δ⁻¹*δ⁻¹)*x⁻¹) := by
        calc
          _ = (δ*δ⁻¹)*(δ*δ⁻¹)*(x*x⁻¹) := by rw [ud, ux]; grind only
          _ = _ := by grind only
      have hbad : (1 : K)=0 := by rw [hz] at h1; grind only
      grind only
    have ut : t*t⁻¹=1 := Field.mul_inv_cancel ht
    have hk : k=0 := by
      calc
        k = (t*k)*t⁻¹ := by
          calc
            _ = (t*t⁻¹)*k := by rw [ut]; grind only
            _ = _ := by grind only
        _ = 0 := by rw [hr]; grind only
    rw [hk]; grind only

/-- The two endpoint terms have the same exact two-ratio factor as the other terms. -/
theorem cancelPairedSlots {K : Type} [CommRing K]
    (a b ca cb ra rb tail : K) :
    (ca*ra*(b-a)+cb*rb*(a-a))*(rb*tail) = (ra*rb)*(ca*(b-a)*tail) ∧
    (ca*ra*(b-b)+cb*rb*(a-b))*(ra*tail) = (ra*rb)*(cb*(a-b)*tail) := by
  grind only

/-- Comparing top two coefficients in the quotient formulation gives
    the same signed scalar constraint, with no condition on the affine slope d. -/
theorem numeratorOfHeadConstraint {K : Type} [CommRing K]
    (g d n h q4 q5 v3 v4 u5 u6 : K)
    (ha : g*v4 = -(q5*u6))
    (hb : g*v3 = h*(g*v4)-q5*u5-q4*u6) :
    g*(d*q5*v3-(d*q4+(d-n)*q5)*v4) =
      -(q5*q5)*(d*u5+(d*(h-1)+n)*u6) := by grind only

end RKResearch.DIRK14.M5.FifthClean

#print axioms RKResearch.DIRK14.M5.FifthClean.physicalFifthDiagonal
#print axioms RKResearch.DIRK14.M5.FifthClean.firstActiveSquare
#print axioms RKResearch.DIRK14.M5.FifthClean.diagonalTimesRead
#print axioms RKResearch.DIRK14.M5.FifthClean.cancelPairedSlots
#print axioms RKResearch.DIRK14.M5.FifthClean.numeratorOfHeadConstraint
