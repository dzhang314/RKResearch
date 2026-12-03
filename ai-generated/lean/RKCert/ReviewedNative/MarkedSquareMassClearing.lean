module

public import RKCert.ReviewedNative.MarkedQuadraturePooling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! When the physical square at each late singleton obeys wv=h², its own w
can be retained (rather than cancelled) in the product of five late masses.
No square identity is needed at the doubled label. -/
namespace RKResearch.Certified.MarkedQuadrature
open scoped BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]

def squareTerms (late : Finset I) (a : I) (c e w h : I→K) (k : ℕ) : K :=
  ∑ i,if i=a then 0 else (c i-c a)*c i^k*
    (if i∈late then h i^2*(∏ j∈late.erase i,w j) else e i^2*w i*(∏ j∈late,w j))

theorem cleared_center (late : Finset I) (a : I) (c e w h v : I→K) (k : ℕ)
    (center : ∑ i,v i*((c i-c a)*c i^k)=0)
    (early : ∀i,i≠a→i∉late→v i=e i^2*w i)
    (single : ∀i∈late,w i*v i=h i^2) : squareTerms late a c e w h k=0 := by
  calc
    _=∑i,(∏ j∈late,w j)*(v i*((c i-c a)*c i^k)):=by
      apply Finset.sum_congr rfl
      intro i _
      by_cases same : i=a
      · subst i
        simp
      · rw [ite_eq_right same]
        by_cases inside : i∈late
        · rw [ite_eq_left inside,←single i inside,←Finset.mul_prod_erase late w inside]
          ring
        · rw [ite_eq_right inside,early i same inside]
          ring
    _=(∏ j∈late,w j)*(∑i,v i*((c i-c a)*c i^k)):=(Finset.mul_sum ..).symm
    _=0:=by rw [center,mul_zero]

theorem singleton_known (w q e : K) (known : w*q=w*e) : w*(q*q)=e^2*w := by
  calc
    _=(w*q)*q:=by ring
    _=(w*e)*q:=by rw [known]
    _=(w*q)*e:=by ring
    _=e^2*w:=by rw [known];ring

end RKResearch.Certified.MarkedQuadrature
