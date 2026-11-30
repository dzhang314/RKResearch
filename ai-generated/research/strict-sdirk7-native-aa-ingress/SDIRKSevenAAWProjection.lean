module

public import SDIRKSevenAAWProjectionData
public import SDIRKSevenCubicBezout
public import SDIRKSevenAAFiniteContact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Primary exact symmetric W-projection of the actual A/A contact -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch.Certified.CoefficientResultant
open scoped Matrix BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 6800000 in
/-- The primitive legacy Q table is evaluated in the unordered sum and
product of the two actual arithmetic spacings. -/
theorem aa_symQ_exact (z u v : K) :
    evalCoeffs (aaSymQ (u+v) z) (u*v)=5040*causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v) := by
  rw [evalCoeffs_cubic]
  norm_num [aaSymQ,causalQ,betaCross,causalAdvance,arithmeticCoeffs,Fin.sum_univ_succ,
    Fin.sum_univ_zero,Nat.factorial]
  ring

set_option maxHeartbeats 6800000 in
/-- The symmetric bare cubic table is exactly four times the native
Hermite Gram, before evaluating any candidate or taking a resultant. -/
theorem aa_symBare_exact (z u v : K) :
    evalCoeffs (aaSymBare (u+v) z) (u*v)=4*reducedCubic z u v := by
  rw [evalCoeffs_cubic]
  norm_num [aaSymBare,reducedCubic,hermiteGram,strippedArithmetic,Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  ring

/-- A common W yields the exact small determinant relation. This
retains every leading-degree drop in both cubic inputs. -/
theorem aa_w_bezout_zero {z u v : K} (point : AAAlgebraicPoint z u v) :
    cubicBezoutDet (aaSymQ (u+v) z) (aaSymBare (u+v) z)=0 := by
  have p : evalCoeffs (aaSymQ (u+v) z) (u*v)=0 := by rw [aa_symQ_exact,point.Q]
  have q : evalCoeffs (aaSymBare (u+v) z) (u*v)=0 := by
    rw [aa_symBare_exact,point.reduced,mul_zero]
  exact cubicBezoutDet_eq_zero_of_common_root _ _ (u*v) p q

/-- A separately verified exact polynomial identity, not a match on
the actual spectral root, transports the degree-(9,30) factor. -/
theorem aa_w_projection_zero_of_identity {z u v : K} (point : AAAlgebraicPoint z u v)
    (identity : ∀ s h : K, cubicBezoutDet (aaSymQ s h) (aaSymBare s h)=
      (aaProjectionFScale:K)*h^4*aaProjectionF s h) :
    aaProjectionF (u+v) z=0 := by
  have e := aa_w_bezout_zero point
  rw [identity] at e
  have nz : (aaProjectionFScale:K)*z^4≠0 :=
    mul_ne_zero (by norm_num [aaProjectionFScale]) (pow_ne_zero 4 point.z0)
  exact (mul_eq_zero.mp e).resolve_left nz

/-- The actual product W also obeys a pivot-free linear relation. No
inverse for this minor is part of the projection conclusion. -/
theorem aa_w_product_numerator {z u v : K} (point : AAAlgebraicPoint z u v) :
    cubicFiberMinor (aaSymQ (u+v) z) (aaSymBare (u+v) z)*(u*v)=
      cubicFiberNumerator (aaSymQ (u+v) z) (aaSymBare (u+v) z) := by
  apply cubic_fiber_mul_of_common_root
  · rw [aa_symQ_exact,point.Q]
  · rw [aa_symBare_exact,point.reduced,mul_zero]

#print axioms aa_symQ_exact
#print axioms aa_symBare_exact
#print axioms aa_w_bezout_zero
#print axioms aa_w_projection_zero_of_identity
#print axioms aa_w_product_numerator

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
