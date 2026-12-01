module
public import ERK12NativeCommonCardinalDeflation
public import ERK12NativeCommonNormalizedNumerator
public import ERKNativeClockBlockLinearReads
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial RKCert.Endpoint CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The localized physical cardinal and head companion are
literally in the deflated numerator kernel, including at the
root where T vanishes. Polynomial cancellation takes place
before evaluation, never through a zero physical factor. -/
theorem common_cardinal_deflated_cross
    (M J : Finset K) (Q q T p : K[X]) {a : K}
    (root : originalLobattoClockD a=0)
    (ds : originalLobattoPolynomial (K:=K)=T*originalDeflatedD M J) (qs : Q=T*q)
    (comp : ((X:K[X])-C a)*p= -(C ((132:K)^3)*Q)) :
    q*cardinalInput a+X*originalDeflatedD M J*p=0 := by
  have f := cardinal_input_original_deflation a root
  have v : ((X:K[X])-C a)*(q*cardinalInput a+X*originalDeflatedD M J*p)=0 := by
    calc
      _ = q*(((X:K[X])-C a)*cardinalInput a)+X*originalDeflatedD M J*(((X:K[X])-C a)*p) := by ring
      _ = _ := by rw [f,comp,ds,qs]; ring
  exact (mul_eq_zero.mp v).resolve_left (X_sub_C_ne_zero _)

/-- A literal common tie excluding its zero-numerator cardinal
pays the required nonzero normalized pivot. This remains true
when q itself still vanishes at the common root after deflation. -/
theorem common_tie_normalized_pivot_ne_zero
    {s : ℕ} {c w : Fin s→K} {U : Submodule K (Fin s→K)} {n : ℕ}
    (M J : Finset K) (Q q T p : K[X]) {a z : K}
    (root : originalLobattoClockD a=0) (a0 : a≠0)
    (d0 : (originalDeflatedD M J).eval a≠0)
    (ds : originalLobattoPolynomial (K:=K)=T*originalDeflatedD M J) (qs : Q=T*q)
    (comp : ((X:K[X])-C a)*p= -(C ((132:K)^3)*Q))
    (tie : blockMatch c (1-z • w) U a n) (head : ¬blockMatch c w U a n)
    (transverse : ¬blockMatch c ((cardinalInput a).eval a • (1:Fin s→K)+p.eval a • w) U a n) :
    q.eval a-a*(originalDeflatedD M J).eval a*z≠0 := by
  intro van
  have cross := congrArg (fun P : K[X]=>P.eval a)
    (common_cardinal_deflated_cross M J Q q T p root ds qs comp)
  change (q*cardinalInput a+X*originalDeflatedD M J*p).eval a=(0:K[X]).eval a at cross
  simp only [eval_add,eval_mul,eval_X,eval_zero] at cross
  have zEq : (a*(originalDeflatedD M J).eval a)*((cardinalInput a).eval a*z+p.eval a)=0 := by
    linear_combination cross-(cardinalInput a).eval a*van
  have cleared := (mul_eq_zero.mp zEq).resolve_left (mul_ne_zero a0 d0)
  exact transverse ((blockMatch_two_feature_read_with_tie tie head _ _).mpr cleared)

/-- Exact forward and backward local common normalization from
the authentic scalar/head tie; the scale is not a guessed profile. -/
theorem common_tie_scalar_of_normalized_numerator
    {s : ℕ} {c w : Fin s→K} {U : Submodule K (Fin s→K)} {n : ℕ}
    (M J : Finset K) (q F p : K[X]) {a z : K}
    (a0 : a≠0) (d0 : (originalDeflatedD M J).eval a≠0)
    (k0 : q.eval a-a*(originalDeflatedD M J).eval a*z≠0)
    (tie : blockMatch c (1-z • w) U a n) (head : ¬blockMatch c w U a n) :
    blockMatch c (((X:K[X])*F).eval a • (1:Fin s→K)+p.eval a • w) U a n ↔
      ((X:K[X])*F).eval a=(a/(q.eval a-a*(originalDeflatedD M J).eval a*z))*
        (commonNormalizedNumerator M J q F p).eval a := by
  rw [blockMatch_two_feature_read_with_tie tie head,div_mul_eq_mul_div,eq_div_iff k0]
  simp only [commonNormalizedNumerator,eval_mul,eval_X,eval_add]
  constructor
  · intro clear
    linear_combination -(a*(originalDeflatedD M J).eval a)*clear
  · intro h
    have eq : -(a*(originalDeflatedD M J).eval a)*((a*F.eval a)*z+p.eval a)=0 := by
      linear_combination h
    exact (mul_eq_zero.mp eq).resolve_left (neg_ne_zero.mpr (mul_ne_zero a0 d0))

#print axioms common_cardinal_deflated_cross
#print axioms common_tie_normalized_pivot_ne_zero
#print axioms common_tie_scalar_of_normalized_numerator
end
end RKResearch.Certified.Graded.ERK12
end
