module

public import RKCert.ReviewedNative.ValuationBivariateSecondHasse
import all RKCert.ReviewedNative.ValuationBivariateSecondHasse
import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

/-! First two coefficients under an arbitrary formal two-variable
substitution; each argument may have an unrestricted tail.
No domain, truncation, division or root assumption is used. -/
namespace RKResearch.Certified.ValuationFiniteJet
open Polynomial

variable {R : Type*} [CommRing R]

theorem bivariate_curve_initial (p : BiPoly R) (x y : R[X]) (hx : x.coeff 0=0) (hy : y.coeff 0=0) :
    let q:=p.eval₂ (compRingHom x) y
    q.coeff 0=mixedCoeff p 0 0 ∧
      q.coeff 1=x.coeff 1*mixedCoeff p 1 0+y.coeff 1*mixedCoeff p 0 1 := by
  let f:=compRingHom x
  have xz : x.eval 0=0 := by rw [←coeff_zero_eq_eval_zero,hx]
  have yz : (evalRingHom (0:R)) y=0 := by
    change y.eval 0=0
    rw [←coeff_zero_eq_eval_zero,hy]
  have fe : (evalRingHom (0:R)).comp f=evalRingHom (0:R) := by
    apply RingHom.ext
    intro t
    simp only [f,RingHom.comp_apply,coe_evalRingHom,coe_compRingHom_apply,eval_comp,xz]
  have read0 (t : BiPoly R) : (t.eval₂ f y).coeff 0=(t.coeff 0).coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    change (evalRingHom (0:R)) (t.eval₂ f y)=_
    rw [hom_eval₂,fe,yz,eval₂_at_zero,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  have outer : p.eval₂ f y=f (p.coeff 0)+y*p.divX.eval₂ f y := eval₂_cut1 f y p
  have inner : (p.coeff 0).comp x=C ((p.coeff 0).coeff 0)+x*((p.coeff 0).divX.comp x) :=
    eval₂_cut1 (C : R→+*R[X]) x (p.coeff 0)
  have comp0 (q : R[X]) : (q.comp x).coeff 0=q.coeff 0 := by
    rw [coeff_zero_eq_eval_zero,eval_comp,xz,←coeff_zero_eq_eval_zero]
  have first : (f (p.coeff 0)).coeff 1=x.coeff 1*(p.coeff 0).coeff 1 := by
    change ((p.coeff 0).comp x).coeff 1=_
    rw [inner,coeff_add,coeff_C_succ,zero_add,mul_coeff_one,hx,zero_mul,zero_add,comp0,coeff_divX]
  refine ⟨read0 p,?_⟩
  change (p.eval₂ f y).coeff 1=_
  rw [outer,coeff_add,first,mul_coeff_one,read0,hy,zero_mul,zero_add,coeff_divX]
  rfl

theorem centered_bivariate_curve (p : BiPoly R) (a b : R) (x y : R[X]) :
    (centered p a b).eval₂ (compRingHom x) y=
      p.eval₂ (compRingHom (x+C a)) (y+C b) := by
  have h : (compRingHom x).comp (taylorAlgHom a).toRingHom=compRingHom (x+C a) := by
    apply RingHom.ext
    intro q
    change (taylor a q).comp x=q.comp (x+C a)
    rw [taylor_apply,Polynomial.comp_assoc,add_comp,X_comp,C_comp]
  rw [centered,eval₂_map,h,taylor_apply,eval₂_comp]
  simp only [eval₂_add,eval₂_X,eval₂_C,coe_compRingHom_apply,C_comp]

end RKResearch.Certified.ValuationFiniteJet
