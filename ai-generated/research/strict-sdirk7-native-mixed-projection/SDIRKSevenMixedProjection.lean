module
public import SDIRKSevenCubicBezout
public import SDIRKSevenHermiteContacts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Native degree-30 projection of an actual guarded mixed SDIRK7 contact -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.CoefficientResultant
open scoped Matrix BigOperators

noncomputable section

section Integral

variable {R : Type*} [CommRing R]

/-- The ascending spacing coefficients of 5040 times the true mixed Q. -/
def mixedProjectionQ (z : R) : Fin 4 → R :=
  ![-2*z^2*(z^4-28*z^3+252*z^2-840*z+840),
    z*(5*z^5-154*z^4+1596*z^3-6720*z^2+10920*z-5040),
    -4*z^6+147*z^5-1890*z^4+10500*z^3-25200*z^2+22680*z-5040,
    z^6-42*z^5+630*z^4-4200*z^3+12600*z^2-15120*z+5040]

/-- The ascending spacing coefficients of twice the bare Hermite cubic. -/
def mixedProjectionG (z : R) : Fin 4 → R :=
  ![-6*z^2*(z^4-20*z^3+160*z^2-600*z+840),
    15*z*(z^5-22*z^4+200*z^3-912*z^2+1992*z-1680),
    -5*(2*z^6-51*z^5+546*z^4-3036*z^3+8928*z^2-12600*z+5040),
    2*(z^6-30*z^5+390*z^4-2760*z^3+11160*z^2-25200*z+25200)]

/-- Primitive mixed spectral factor, ascending integral coefficient order.
Its nonmonic leading coefficient is retained in the data. -/
def mixedFactor30Coeffs : List ℤ :=
  [758803748290560000000, -9105644979486720000000, 46463566660632576000000,
   -139236100170596352000000, 281310552219045888000000, -413913894625566720000000,
   465607481554794700800000, -413804133245505945600000, 297448329512510668800000,
   -175958266128132096000000, 86801540734092441600000, -36074193742091151360000,
   12730484513379225600000, -3837824994162216960000, 992740432888560384000,
   -221001886696695552000, 42412117937027328000, -7019141304413952000,
   1000877099091206400, -122684032005696000, 12878257498142400,
   -1151279705520000, 86982962517360, -5496995206080, 286550087760,
   -12088992480, 401846136, -10116016, 181000, -2048, 11]

def mixedFactor30 (z : R) : R :=
  mixedFactor30Coeffs.foldr (fun (c : ℤ) (t : R) => (c:R)+z*t) 0

def mixedFiberDen (z : R) : R := cubicFiberMinor (mixedProjectionQ z) (mixedProjectionG z)
def mixedFiberNum (z : R) : R := cubicFiberNumerator (mixedProjectionQ z) (mixedProjectionG z)

set_option maxHeartbeats 7500000 in
set_option maxRecDepth 4096 in
/-- The signed cubic Bézout determinant is the small exact mixed projection.
All entries and coefficients remain in the universal integer ring. -/
theorem mixed_bezout_factor (z : R) :
    cubicBezoutDet (mixedProjectionQ z) (mixedProjectionG z)=-(48:R)*z^4*mixedFactor30 z := by
  rw [cubicBezoutDet,Matrix.det_fin_three]
  norm_num [cubicBezout,coeffWedge,mixedProjectionQ,mixedProjectionG,mixedFactor30,
    mixedFactor30Coeffs,List.foldr]
  ring

end Integral

variable {K : Type*} [Field K] [CharZero K]

theorem eval_mixedProjectionQ (z s : K) :
    evalCoeffs (mixedProjectionQ z) s=5040*causalQ z zeroCausalCoeffs (arithmeticCoeffs s) := by
  norm_num [evalCoeffs_cubic,mixedProjectionQ,zeroCausalCoeffs,arithmeticCoeffs,
    causalQ,causalAdvance,betaCross,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

theorem eval_mixedProjectionG (z s : K) :
    evalCoeffs (mixedProjectionG z) s=2*reducedMixedCubic z s := by
  norm_num [evalCoeffs_cubic,mixedProjectionG,reducedMixedCubic,hermiteGram,
    strippedZero,strippedArithmetic]
  ring

/-- Kernel-level consequences of a true common finite spacing.
The fiber relation is not a division statement. -/
structure MixedProjectionRead (z s : K) : Prop where
  sylvester : fixedResultant (mixedProjectionQ z) (mixedProjectionG z)=0
  spectral : mixedFactor30 z=0
  fiber : mixedFiberDen z*s=mixedFiberNum z

theorem mixed_projection_of_contacts {z s : K} (hz : z≠0)
    (q : causalQ z zeroCausalCoeffs (arithmeticCoeffs s)=0)
    (g : reducedMixedCubic z s=0) : MixedProjectionRead z s := by
  have qa : evalCoeffs (mixedProjectionQ z) s=0 := by rw [eval_mixedProjectionQ,q,mul_zero]
  have ga : evalCoeffs (mixedProjectionG z) s=0 := by rw [eval_mixedProjectionG,g,mul_zero]
  have b := cubicBezoutDet_eq_zero_of_common_root _ _ s qa ga
  rw [mixed_bezout_factor] at b
  have nz : -(48:K)*z^4≠0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hz)
  exact ⟨fixedResultant_eq_zero_of_common_root _ _ (by decide) s qa ga,
    (mul_eq_zero.mp b).resolve_left nz,cubic_fiber_mul_of_common_root _ _ s qa ga⟩

omit [CharZero K] in
/-- Uniqueness of the spacing has its own explicit finite-algebra guard. -/
theorem MixedProjectionRead.spacing_of_minor {z s : K} (h : MixedProjectionRead z s)
    (hn : mixedFiberDen z≠0) : s=mixedFiberNum z/mixedFiberDen z := by
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact h.fiber

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

theorem actual_ZA_degree30_projection
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : A 2 1=0) (b5 : b 5≠0) (hr : rearNearTap γ A b≠0)
    (h1 : rearFirstGap γ A≠1) (h2 : rearFirstGap γ A≠2) :
    MixedProjectionRead γ⁻¹ (rearFirstGap γ A) := by
  obtain ⟨q,g⟩ := actual_ZA_hermite_contact ho ha hd hγ hf b5 hr h1 h2
  exact mixed_projection_of_contacts (inv_ne_zero hγ) q g

theorem actual_AZ_degree30_projection
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (h1 : frontFirstGap γ A≠1) (h2 : frontFirstGap γ A≠2) :
    MixedProjectionRead γ⁻¹ (frontFirstGap γ A) := by
  obtain ⟨q,g⟩ := actual_AZ_hermite_contact ho ha hd hγ hf hr h1 h2
  exact mixed_projection_of_contacts (inv_ne_zero hγ) q g

#print axioms mixed_bezout_factor
#print axioms actual_ZA_degree30_projection
#print axioms actual_AZ_degree30_projection

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
