module
public import SDIRKSevenUniversalHermite
public import SDIRKSevenExactCrossContacts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Guarded Hermite deflation of the actual strict SDIRK7 contacts -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def hermiteStrip (s : K) : K := s^3*(s-1)^2*(s-2)

/-- Arithmetic cubic features after stripping the geometric z and all
six orders of the Hermite contacts 0³, 1², 2. -/
def strippedArithmetic (z s : K) : Fin 4 → K :=
  ![-s^2*(2*s-1), z*s*(s-1)^2/2, -z^2*(s-2)*(s-1)*(2*s-1)/2,
    z^3*(s-2)*(2*s^2-6*s+3)/2]

def strippedZero (z : K) : Fin 4 → K := ![-2,z/2,-z^2,z^3]

theorem arithmetic_feature_strip (z s : K) :
    cubicFeatures (scaleProfile z (arithmeticCoeffs s))=
      (z*hermiteStrip s) • strippedArithmetic z s := by
  funext i
  fin_cases i <;> norm_num [cubicFeatures,scaleProfile,arithmeticCoeffs,hermiteStrip,
    strippedArithmetic,Pi.smul_apply,smul_eq_mul] <;> ring

theorem zero_feature_strip (z : K) :
    cubicFeatures (scaleProfile z zeroCausalCoeffs)=z • strippedZero z := by
  funext i
  fin_cases i <;> norm_num [cubicFeatures,scaleProfile,zeroCausalCoeffs,strippedZero,
    Pi.smul_apply,smul_eq_mul] <;> ring

def reducedCubic (z u v : K) : K :=
  hermiteGram (strippedArithmetic z u) (strippedArithmetic z v)

def reducedMixedCubic (z s : K) : K :=
  hermiteGram (strippedZero z) (strippedArithmetic z s)

def arithmeticHermiteLift (z u v : K) : K :=
  hermiteQuotient (scaleProfile z (arithmeticCoeffs u)) (scaleProfile z (arithmeticCoeffs v))

/-- The simultaneous exact two-strip identity on arithmetic profiles.
It holds also at all the exceptional spacings. -/
theorem arithmetic_hermite (z u v : K) :
    causalP z (arithmeticCoeffs u) (arithmeticCoeffs v)=
      causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v)*arithmeticHermiteLift z u v-
      z^4*hermiteStrip u*hermiteStrip v*reducedCubic z u v/54432000 := by
  rw [universal_hermite z (arithmeticCoeffs u) (arithmeticCoeffs v),
    arithmetic_feature_strip,arithmetic_feature_strip,hermiteGram_smul]
  unfold arithmeticHermiteLift reducedCubic
  ring

theorem mixed_hermite (z s : K) :
    causalP z zeroCausalCoeffs (arithmeticCoeffs s)=
      causalQ z zeroCausalCoeffs (arithmeticCoeffs s)*
        hermiteQuotient (scaleProfile z zeroCausalCoeffs) (scaleProfile z (arithmeticCoeffs s))-
      z^4*hermiteStrip s*reducedMixedCubic z s/54432000 := by
  rw [universal_hermite z zeroCausalCoeffs (arithmeticCoeffs s),
    zero_feature_strip,arithmetic_feature_strip,hermiteGram_smul]
  unfold reducedMixedCubic
  ring

omit [CharZero K] in
lemma hermiteStrip_ne_zero {s : K} (s0 : s≠0) (s1 : s≠1) (s2 : s≠2) :
    hermiteStrip s≠0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero 3 s0) (pow_ne_zero 2 (sub_ne_zero.mpr s1)))
    (sub_ne_zero.mpr s2)

private lemma inverse_contact {a w : K} (an : a≠0) (h : 0=-(a*w/54432000)) :
    w=0 := by
  have e : a*w/54432000=0 := neg_eq_zero.mp h.symm
  have f := (div_eq_iff (by norm_num : (54432000:K)≠0)).mp e
  rw [zero_mul] at f
  exact (mul_eq_zero.mp f).resolve_left an

/-- On the explicit chart guards, no denominator involving a jet of Q or
the crossing center T is required. -/
theorem reduced_cubic_of_QP {z u v : K} (hz : z≠0)
    (u0 : u≠0) (u1 : u≠1) (u2 : u≠2) (v0 : v≠0) (v1 : v≠1) (v2 : v≠2)
    (hQ : causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v)=0)
    (hP : causalP z (arithmeticCoeffs u) (arithmeticCoeffs v)=0) :
    reducedCubic z u v=0 := by
  have e := arithmetic_hermite z u v
  rw [hQ,hP,zero_mul,zero_sub] at e
  exact inverse_contact
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hz) (hermiteStrip_ne_zero u0 u1 u2))
      (hermiteStrip_ne_zero v0 v1 v2)) e

theorem reduced_mixed_cubic_of_QP {z s : K} (hz : z≠0)
    (s0 : s≠0) (s1 : s≠1) (s2 : s≠2)
    (hQ : causalQ z zeroCausalCoeffs (arithmeticCoeffs s)=0)
    (hP : causalP z zeroCausalCoeffs (arithmeticCoeffs s)=0) :
    reducedMixedCubic z s=0 := by
  have e := mixed_hermite z s
  rw [hQ,hP,zero_mul,zero_sub] at e
  exact inverse_contact (mul_ne_zero (pow_ne_zero 4 hz) (hermiteStrip_ne_zero s0 s1 s2)) e

/-- The doubly top coefficient of the symmetric quadratic lift, in the
primitive normalization Q_legacy=5040 Q. -/
def legacyTail (z : K) : K :=
  3*z^8-144*z^7+2712*z^6-25920*z^5+135600*z^4-
    389760*z^3+584640*z^2-403200*z+100800

theorem legacyTail_eq (z : K) :
    legacyTail z=1209600*hermiteQuotient (scaleProfile z zeroCausalCoeffs)
      (scaleProfile z zeroCausalCoeffs) := by
  norm_num [legacyTail,hermiteQuotient,squareFeatures,scaleProfile,zeroCausalCoeffs]
  ring

/-- Integer-normalized polynomial matching the existing double-jet replay.
Its verification by coefficient comparison is independent of this Lean proof. -/
def legacyCubicContact (z u v : K) : K :=
  (5040*causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v))*legacyTail z-
    112*z^4*reducedCubic z u v

/-- Exact algebraic join in the previous integer normalization. -/
theorem legacy_hermite_identity (z u v : K) :
    6096384000*causalP z (arithmeticCoeffs u) (arithmeticCoeffs v)=
      (5040*causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v))*
        (1209600*arithmeticHermiteLift z u v-hermiteStrip u*hermiteStrip v*legacyTail z)+
      hermiteStrip u*hermiteStrip v*legacyCubicContact z u v := by
  rw [arithmetic_hermite]
  unfold legacyCubicContact
  ring

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- Actual native A/A contact: Q and both forms of the Hermite cubic
vanish. The zero strides are earned by literal chronology; 1,2 remain
explicit hypotheses rather than a claimed native exceptional-case proof. -/
theorem actual_AA_hermite_contact
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (b5 : b 5≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) :
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let v := rearFirstGap γ A
    (5040*causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v)=0) ∧
      reducedCubic z u v=0 ∧ legacyCubicContact z u v=0 := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  have e := actual_causal_QP ho ha hd hγ true true hf ⟨b5,hr⟩
  change causalQ z (causalPhaseCoeffs u true) (causalPhaseCoeffs v true)=0 ∧
    causalP z (causalPhaseCoeffs u true) (causalPhaseCoeffs v true)=0 at e
  simp only [A_causal_coeffs] at e
  have u0 : u≠0 := (actual_front_local_reads ho ha hd hγ).first_ne
  have v0 : v≠0 := (actual_rear_local_reads ho ha hd hγ b5).first_ne
  have rr := reduced_cubic_of_QP (inv_ne_zero hγ) u0 u1 u2 v0 v1 v2 e.1 e.2
  refine ⟨by rw [e.1,mul_zero],rr,?_⟩
  change legacyCubicContact z u v=0
  rw [legacyCubicContact,e.1,rr,mul_zero,zero_mul,mul_zero,sub_self]

theorem actual_ZA_hermite_contact
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : A 2 1=0) (b5 : b 5≠0) (hr : rearNearTap γ A b≠0)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) :
    let v := rearFirstGap γ A
    causalQ γ⁻¹ zeroCausalCoeffs (arithmeticCoeffs v)=0 ∧ reducedMixedCubic γ⁻¹ v=0 := by
  obtain ⟨q,p⟩ := actual_ZA_scalar_contact ho ha hd hγ hf b5 hr
  exact ⟨q,reduced_mixed_cubic_of_QP (inv_ne_zero hγ)
    (actual_rear_local_reads ho ha hd hγ b5).first_ne v1 v2 q p⟩

theorem actual_AZ_hermite_contact
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2) :
    let u := frontFirstGap γ A
    causalQ γ⁻¹ zeroCausalCoeffs (arithmeticCoeffs u)=0 ∧ reducedMixedCubic γ⁻¹ u=0 := by
  obtain ⟨q,p⟩ := actual_AZ_scalar_contact ho ha hd hγ hf hr
  exact ⟨q,reduced_mixed_cubic_of_QP (inv_ne_zero hγ)
    (actual_front_local_reads ho ha hd hγ).first_ne u1 u2 q p⟩

#print axioms arithmetic_hermite
#print axioms legacy_hermite_identity
#print axioms actual_AA_hermite_contact
#print axioms actual_ZA_hermite_contact
#print axioms actual_AZ_hermite_contact

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
