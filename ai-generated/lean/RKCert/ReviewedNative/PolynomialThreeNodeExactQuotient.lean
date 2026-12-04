module

public import RKCert.ReviewedNative.PolynomialQuadraticSimpleRootQuotient
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section
namespace RKResearch.Certified.PolynomialSimpleQuotient
open Polynomial
variable {K : Type*} [Field K]

/-- Three successive divisions by monic linear polynomials; no denominator
depending on the evaluation point occurs. -/
noncomputable def strip (a b c : K) (p : K[X]) : K[X] :=
  ((p /ₘ (X-C a)) /ₘ (X-C b)) /ₘ (X-C c)

private theorem inherit_root {a b : K} {p q : K[X]} (neq : a≠b) (eq : (X-C a)*q=p)
    (r : p.eval b=0) : q.eval b=0 := by
  rw [←eq,eval_mul,eval_sub,eval_X,eval_C] at r
  exact (mul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr neq.symm)

theorem three_times_strip (p : K[X]) {a b c : K} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (p₀ : p.eval a=0) (p₁ : p.eval b=0) (p₂ : p.eval c=0) :
    three a b c*strip a b c p=p := by
  let q:=p /ₘ (X-C a)
  let r:=q /ₘ (X-C b)
  have e : (X-C a)*q=p:=mul_divByMonic_eq_iff_isRoot.mpr p₀
  have f : (X-C b)*r=q:=mul_divByMonic_eq_iff_isRoot.mpr (inherit_root ab e p₁)
  have h : (X-C c)*strip a b c p=r:=
    mul_divByMonic_eq_iff_isRoot.mpr (inherit_root bc f (inherit_root ac e p₂))
  change (X-C a)*(X-C b)*(X-C c)*strip a b c p=p
  calc
    _=(X-C a)*((X-C b)*((X-C c)*strip a b c p)):=by ring
    _=p:=by rw [h,f,e]

end RKResearch.Certified.PolynomialSimpleQuotient
