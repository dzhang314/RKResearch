module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPrincipalPower
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPolynomialJet
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A finite exact prefix certificate excludes a punctured residue-zero
neighborhood. This avoids formal power-series convergence, Henselian
extensions, discreteness, and whole-polynomial resultants. The
coefficient-prefix tests themselves are characteristic-zero identities;
only the final leading coefficient is tested in the residue field. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial PrincipalPower

section Ring
variable {D R S : Type*} [CommRing D] [CommRing R] [CommRing S]

theorem leading_near_impossible [IsDomain R] (ρ : R→+*S) (x d : R) (n : ℕ)
    (nx : x≠0) (small : ρ x=0) (live : ρ d≠0)
    (fit : Near x (n+1) (x^n*d) 0) : False := by
  have a : x^(n+1)∣x^n*d:=by simpa only [Near,sub_zero] using fit
  have b : x∣d:=by simpa only [pow_one] using dvd_power_cancel nx n 1 a
  obtain ⟨q,hq⟩:=b
  exact live (by rw [hq,map_mul,small,zero_mul])

/-- A truncated Bézout certificate with live leading term is sufficient
even when the polynomial system has an exact branch at x=0. -/
theorem truncated_bezout_impossible [IsDomain R] (ρ : R→+*S)
    (x p q a b d : R) (n : ℕ) (nx : x≠0) (small : ρ x=0) (live : ρ d≠0)
    (p0 : p=0) (q0 : q=0) (fit : Near x (n+1) (a*p+b*q) (x^n*d)) : False := by
  have z : Near x (n+1) (x^n*d) 0:=by
    exact near_symm (by simpa only [p0,q0,mul_zero,add_zero] using fit)
  exact leading_near_impossible ρ x d n nx small live z

/-- A local polynomial factor only has to be paid modulo x^(n+1).
The complementary factor is a unit at the actual residue. This
also permits a different certified factor on each remaining fibre. -/
theorem truncated_local_factor_impossible [IsDomain R] (ρ : R→+*S)
    (x p q g h j d : R) (n : ℕ) (nx : x≠0) (small : ρ x=0)
    (unit : IsUnit h) (live : ρ d≠0) (p0 : p=0) (q0 : q=0)
    (first : Near x (n+1) p (g*h))
    (second : Near x (n+1) q (g*j+x^n*d)) : False := by
  have a : Near x (n+1) (g*h) 0:=by rw [p0] at first;exact near_symm first
  have b : x^(n+1)∣h*g:=by simpa only [Near,sub_zero,mul_comm g h] using a
  obtain ⟨s,hs⟩:=dvd_mul_unit_cancel unit b
  have c : Near x (n+1) (g*j+x^n*d) 0:=by rw [q0] at second;exact near_symm second
  obtain ⟨t,ht⟩:=c
  change g*j+x^n*d-0=x^(n+1)*t at ht
  rw [hs] at ht
  have z : Near x (n+1) (x^n*d) 0:=⟨t-s*j,by linear_combination ht⟩
  exact leading_near_impossible ρ x d n nx small live z

theorem eval₂_prefix_near (f : D→+*R) (x : R) (n : ℕ) (p q : D[X])
    (fit : ∀ i<n,(p-q).coeff i=0) :
    Near x n (p.eval₂ f x) (q.eval₂ f x) := by
  have h : (X:D[X])^n∣p-q:=(X_pow_dvd_iff).2 fit
  have e:=map_dvd (eval₂RingHom f x) h
  simpa only [Near,coe_eval₂RingHom,eval₂_X_pow,eval₂_sub] using e

theorem eval₂_residue_at_zero (ρ : R→+*S) (f : D→+*R) (x : R) (p : D[X])
    (small : ρ x=0) :
    ρ (p.eval₂ f x)=ρ (f (p.coeff 0)) := by
  rw [hom_eval₂,small,eval₂_at_zero,RingHom.comp_apply]

/-- All verified low coefficients belong to the actual polynomial
identity over D, which may itself be a polynomial coefficient ring
in a second variable. The ring map specializes that variable. -/
theorem eval₂_bezout_prefix_impossible [IsDomain R] (ρ : R→+*S) (f : D→+*R)
    (x : R) (n : ℕ) (p q a b e : D[X]) (nx : x≠0) (small : ρ x=0)
    (live : ρ (f (e.coeff 0))≠0) (p0 : p.eval₂ f x=0) (q0 : q.eval₂ f x=0)
    (fit : ∀ i<n+1,(a*p+b*q-(X:D[X])^n*e).coeff i=0) : False := by
  have z:=eval₂_prefix_near f x (n+1) (a*p+b*q) ((X:D[X])^n*e) fit
  have h : Near x (n+1) ((a.eval₂ f x)*(p.eval₂ f x)+(b.eval₂ f x)*(q.eval₂ f x))
      (x^n*e.eval₂ f x):=by
    simpa only [eval₂_add,eval₂_mul,eval₂_X_pow] using z
  have elive : ρ (e.eval₂ f x)≠0:=by rw [eval₂_residue_at_zero ρ f x e small];exact live
  exact truncated_bezout_impossible ρ x _ _ _ _ _ n nx small elive p0 q0 h

end Ring

variable {K : Type*} [Field K] {D : Type*} [CommRing D]

/-- Only the two finite coefficient-prefix identities and the two
constant coefficient unit tests are needed for the punctured local
factor obstruction at an actual valuation place. -/
theorem valuation_local_factor_prefix_impossible (T : ValuationSubring K) (f : D→+*T)
    (x : T) (n : ℕ) (p q g h j e : D[X]) (nx : x≠0)
    (small : IsLocalRing.residue T x=0)
    (hLive : IsLocalRing.residue T (f (h.coeff 0))≠0)
    (eLive : IsLocalRing.residue T (f (e.coeff 0))≠0)
    (p0 : p.eval₂ f x=0) (q0 : q.eval₂ f x=0)
    (first : ∀ i<n+1,(p-g*h).coeff i=0)
    (second : ∀ i<n+1,(q-g*j-(X:D[X])^n*e).coeff i=0) : False := by
  have a:=eval₂_prefix_near f x (n+1) p (g*h) first
  have a' : Near x (n+1) (p.eval₂ f x) ((g.eval₂ f x)*(h.eval₂ f x)):=by
    simpa only [eval₂_mul] using a
  have bfit : ∀ i<n+1,(q-(g*j+(X:D[X])^n*e)).coeff i=0:=by
    intro i hi
    have eq : q-(g*j+(X:D[X])^n*e)=q-g*j-(X:D[X])^n*e:=by
      rw [sub_add_eq_sub_sub]
    rw [eq]
    exact second i hi
  have b:=eval₂_prefix_near f x (n+1) q (g*j+(X:D[X])^n*e) bfit
  have b' : Near x (n+1) (q.eval₂ f x) ((g.eval₂ f x)*(j.eval₂ f x)+x^n*e.eval₂ f x):=by
    simpa only [eval₂_add,eval₂_mul,eval₂_X_pow] using b
  have hlive : IsLocalRing.residue T (h.eval₂ f x)≠0:=by
    rw [eval₂_residue_at_zero (IsLocalRing.residue T) f x h small]
    exact hLive
  have elive : IsLocalRing.residue T (e.eval₂ f x)≠0:=by
    rw [eval₂_residue_at_zero (IsLocalRing.residue T) f x e small]
    exact eLive
  exact truncated_local_factor_impossible (IsLocalRing.residue T) x _ _ _ _ _ _ n nx small
    (residue_ne_isUnit T _ hlive) elive p0 q0 a' b'

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
