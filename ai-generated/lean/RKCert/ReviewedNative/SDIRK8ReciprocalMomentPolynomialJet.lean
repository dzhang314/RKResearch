module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentValuationCore
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPrincipalPower
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A unit derivative in the residue field upgrades an approximate
root to an exact principal-power congruence. The polynomial is kept
as a composition of finite moment reads, not expanded into a table
of coefficients. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial PrincipalPower

section Ring
variable {R : Type*} [CommRing R]

theorem polynomial_difference_eval (p : R[X]) (a b : R) :
    p.eval a-p.eval b=(a-b)*(p /ₘ (X-C b)).eval a := by
  have e:=congrArg (fun P : R[X]=>P.eval a) (modByMonic_add_div p (X-C b))
  simp only [modByMonic_X_sub_C_eq_C_eval,eval_add,eval_mul,eval_sub,eval_X,eval_C] at e
  linear_combination -e

theorem derivative_divided_difference (p : R[X]) (b : R) :
    p.derivative.eval b=(p /ₘ (X-C b)).eval b := by
  have e:=modByMonic_add_div p (X-C b)
  rw [modByMonic_X_sub_C_eq_C_eval] at e
  have d:=congrArg (fun P : R[X]=>P.derivative.eval b) e
  simpa [derivative_mul,derivative_X_sub_C] using d.symm

theorem derivative_ne_of_scaled_factor [IsDomain R] (p q : R[X]) (c d w : R)
    (eq : C c*p=C d*q) (nd : d≠0) (live : q.derivative.eval w≠0) :
    p.derivative.eval w≠0 := by
  intro z
  have e:=congrArg (fun P : R[X]=>P.derivative.eval w) eq
  simp only [derivative_C_mul,eval_mul,eval_C,z,mul_zero] at e
  exact mul_ne_zero nd live e.symm

end Ring

variable {K : Type*} [Field K]

theorem residue_ne_isUnit (T : ValuationSubring K) (a : T)
    (h : IsLocalRing.residue T a≠0) : IsUnit a := by
  refine isUnit_iff_exists_inv.mpr ⟨unitReciprocal T a h,?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ (coe_ne_zero_of_residue_ne T a h)

/-- No Hensel completeness is needed: the actual root already exists.
A simple root of the reduced polynomial pays any known order of
the candidate's defect, even for nondiscrete valuation rings. -/
theorem polynomial_near_of_simple_residue_root (T : ValuationSubring K)
    (p : T[X]) (a b x : T) (n : ℕ)
    (same : IsLocalRing.residue T a=IsLocalRing.residue T b)
    (derivative_live : (p.map (IsLocalRing.residue T)).derivative.eval (IsLocalRing.residue T b)≠0)
    (root : p.eval a=0) (approx : x^n∣p.eval b) :
    Near x n a b := by
  let ρ:=IsLocalRing.residue T
  let q:=p /ₘ (X-C b)
  have read : ρ (q.eval a)=(p.map ρ).derivative.eval (ρ b):=by
    calc
      _=(q.map ρ).eval (ρ a):=(eval_map_apply ρ (p:=q) a).symm
      _=(q.map ρ).eval (ρ b):=by rw [same]
      _=ρ (q.eval b):=eval_map_apply ρ (p:=q) b
      _=ρ (p.derivative.eval b):=by rw [derivative_divided_difference p b]
      _=_:=by rw [derivative_map,eval_map_apply]
  have nz : ρ (q.eval a)≠0:=by rw [read];exact derivative_live
  have unit := residue_ne_isUnit T (q.eval a) nz
  obtain ⟨r,hr⟩:=approx
  have e:=polynomial_difference_eval p a b
  rw [root,hr] at e
  apply dvd_mul_unit_cancel unit
  refine ⟨-r,?_⟩
  change q.eval a*(a-b)=x^n*(-r)
  linear_combination -e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
