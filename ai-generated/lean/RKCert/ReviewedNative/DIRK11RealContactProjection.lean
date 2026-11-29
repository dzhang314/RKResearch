module

public import RKCert.ReviewedNative.DIRK11RealContactSigns
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Named scalar projection of the fixed real arithmetic DAG. The
contact is now a literal polynomial root condition over the real field,
not an assertion about the sign of an untyped numeric output. -/
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact

open Polynomial
open scoped Polynomial

noncomputable def cubic (a b c d : ℝ) : ℝ[X] :=
  C a+C b*X+C c*X^2+C d*X^3

theorem cubic_eval (a b c d u : ℝ) :
    (cubic a b c d).eval u=a+b*u+c*u^2+d*u^3 := by simp [cubic]

/-- Source registers 340,343,346,349 are the four coefficients of
the fixed-pivot quotient of U J4(z U) by Pg. Calling it barH does
not assert that the pivot solver has already been proved sound. -/
noncomputable def barH (x : Inputs) : ℝ[X] :=
  cubic (v340 x) (v343 x) (v346 x) (v349 x)

/-- Source registers 457,460,463,466 are the four coefficients
produced by the same computation for delta. -/
noncomputable def barDelta (x : Inputs) : ℝ[X] :=
  cubic (v457 x) (v460 x) (v463 x) (v466 x)

noncomputable def Gamma (x : Inputs) : ℝ[X] :=
  cubic (v489 x) (v490 x) (v491 x) (v492 x)

noncomputable def epsilon (x : Inputs) := v480 x
noncomputable def secondRootClock (x : Inputs) := v130 x
noncomputable def thirdRootClock (x : Inputs) := (-v491 x)/v492 x-x.r-secondRootClock x

theorem barH_at_first (x : Inputs) : (barH x).eval x.r=v478 x := by
  simp only [barH,cubic_eval,v478,v477,v476,v475,v474,v473,v3]
  ring

theorem epsilon_eq (x : Inputs) :
    epsilon x=(barDelta x).eval x.r/(barH x).eval x.r := by
  simp only [epsilon,barDelta,barH,cubic_eval,v480,v479,v478,v477,v476,v475,
    v474,v473,v472,v471,v470,v469,v468,v467,v3,div_eq_mul_inv]
  congr 1 <;> ring

theorem gamma_eval (x : Inputs) (u : ℝ) :
    (Gamma x).eval u=(barDelta x).eval u-epsilon x*(barH x).eval u := by
  simp only [Gamma,barDelta,barH,cubic_eval,epsilon,v489,v490,v491,v492,
    v485,v486,v487,v488,v481,v482,v483,v484,v31]
  norm_num
  ring

theorem signal_eq (x : Inputs) : value x=(Gamma x).eval (secondRootClock x) := by
  simp only [value,Gamma,cubic_eval,secondRootClock,v498,v497,v496,v495,v494,v493]
  ring

theorem gamma_left {x : Inputs} (h : End0.Domain x) : (Gamma x).eval (secondRootClock x)<0 := by
  rw [←signal_eq]
  exact left h

theorem gamma_right {x : Inputs} (h : End1.Domain x) : 0<(Gamma x).eval (secondRootClock x) := by
  rw [←signal_eq]
  exact right h

theorem gamma_calibrated (x : Inputs) (h : (barH x).eval x.r≠0) : (Gamma x).eval x.r=0 := by
  rw [gamma_eval,epsilon_eq,div_mul_cancel₀ _ h,sub_self]

/-- The trace supplies the actual third root of the projected
contact polynomial once the two earlier roots are distinct. -/
theorem cubic_trace_root (a b c d r s : ℝ)
    (hd : d≠0) (dis : r≠s) (hr : (cubic a b c d).eval r=0) (hs : (cubic a b c d).eval s=0) :
    (cubic a b c d).eval (-c/d-r-s)=0 := by
  let t := -c/d-r-s
  have tr : c+d*(r+s+t)=0 := by
    unfold t
    field_simp [hd]
    ring
  let p := b-d*(r*s+r*t+s*t)
  let q := a+d*r*s*t
  have e (u : ℝ) : (cubic a b c d).eval u=d*(u-r)*(u-s)*(u-t)+p*u+q := by
    rw [cubic_eval]
    calc
      _ = d*(u-r)*(u-s)*(u-t)+p*u+q+(c+d*(r+s+t))*u^2 := by dsimp [p,q]; ring
      _ = _ := by rw [tr,zero_mul,add_zero]
  rw [e r,sub_self,mul_zero,zero_mul,zero_mul,zero_add] at hr
  rw [e s,sub_self,mul_zero,zero_mul,zero_add] at hs
  have p0 : p=0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr dis)
    calc
      p*(r-s)=(p*r+q)-(p*s+q) := by ring
      _ = 0 := by rw [hr,hs,sub_self]
  have q0 : q=0 := by simpa [p0] using hr
  change (cubic a b c d).eval t=0
  rw [e,sub_self,mul_zero,p0,q0,zero_mul,zero_add,zero_add]

theorem gamma_trace (x : Inputs) (h : (barH x).eval x.r≠0) (lead : v492 x≠0)
    (dis : x.r≠secondRootClock x) (mark : value x=0) :
    (Gamma x).eval (thirdRootClock x)=0 := by
  have hr := gamma_calibrated x h
  have hs : (Gamma x).eval (secondRootClock x)=0 := (signal_eq x).symm.trans mark
  exact cubic_trace_root _ _ _ _ _ _ lead dis hr hs

end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.gamma_left
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.gamma_trace
