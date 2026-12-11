module

public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A second-order implicit congruence from the six translated
coefficients of a bivariate polynomial. Higher coefficients are
carried by three literal divX steps, not expanded. -/
namespace RKResearch.Certified.ValuationFiniteJet
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

abbrev BiPoly (R : Type*) [CommRing R] := Polynomial (Polynomial R)

def mixedCoeff (p : BiPoly R) (i j : ℕ) : R := (p.coeff j).coeff i

noncomputable def centered (p : BiPoly R) (a b : R) : BiPoly R :=
  (taylor (C b) p).map (taylorAlgHom a).toRingHom

theorem centered_eval₂ (p : BiPoly R) (a b x y : R) :
    (centered p a b).eval₂ (evalRingHom x) y =
      p.eval₂ (evalRingHom (x+a)) (y+b) := by
  rw [centered,Polynomial.eval₂_map]
  have e : (evalRingHom x).comp (taylorAlgHom a).toRingHom=evalRingHom (x+a) := by
    apply RingHom.ext
    intro q
    exact taylor_eval a q x
  rw [e,taylor_apply,Polynomial.eval₂_comp]
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_X,Polynomial.eval₂_C,
    Polynomial.coe_evalRingHom,Polynomial.eval_C]

/-- The raw translated coefficient is the iterated Hasse derivative,
with the outer, second variable read first. -/
theorem centered_mixed_hasse (p : BiPoly R) (a b : R) (i j : ℕ) :
    mixedCoeff (centered p a b) i j =
      (hasseDeriv i ((hasseDeriv j p).eval (C b))).eval a := by
  rw [mixedCoeff,centered,Polynomial.coeff_map]
  change (taylor a ((taylor (C b) p).coeff j)).coeff i=_
  rw [taylor_coeff,taylor_coeff]

private theorem eval₂_cut1 (f : R→+*S) (x : S) (p : R[X]) :
    p.eval₂ f x=f (p.coeff 0)+x*p.divX.eval₂ f x := by
  calc
    p.eval₂ f x=(X*p.divX+C (p.coeff 0)).eval₂ f x :=
      congrArg (fun q : R[X]=>q.eval₂ f x) (X_mul_divX_add p).symm
    _=_ := by
      simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      exact add_comm _ _

private theorem eval₂_cut2 (f : R→+*S) (x : S) (p : R[X]) :
    p.eval₂ f x=f (p.coeff 0)+f (p.coeff 1)*x+x^2*p.divX.divX.eval₂ f x := by
  rw [eval₂_cut1 f x p,eval₂_cut1 f x p.divX]
  simp only [coeff_divX]
  ring

private theorem eval₂_cut3 (f : R→+*S) (x : S) (p : R[X]) :
    p.eval₂ f x=f (p.coeff 0)+f (p.coeff 1)*x+f (p.coeff 2)*x^2+
      x^3*p.divX.divX.divX.eval₂ f x := by
  rw [eval₂_cut1 f x p,eval₂_cut1 f x p.divX,eval₂_cut1 f x p.divX.divX]
  simp only [coeff_divX]
  ring

private theorem eval_cut1 (p : R[X]) (x : R) :
    p.eval x=p.coeff 0+x*p.divX.eval x :=
  eval₂_cut1 (RingHom.id R) x p

private theorem eval_cut2 (p : R[X]) (x : R) :
    p.eval x=p.coeff 0+p.coeff 1*x+x^2*p.divX.divX.eval x :=
  eval₂_cut2 (RingHom.id R) x p

private theorem eval_cut3 (p : R[X]) (x : R) :
    p.eval x=p.coeff 0+p.coeff 1*x+p.coeff 2*x^2+x^3*p.divX.divX.divX.eval x :=
  eval₂_cut3 (RingHom.id R) x p

theorem diagonal_second_remainder (p : BiPoly R) (η d : R) :
    ∃ r : R,p.eval₂ (evalRingHom (η*d)) η=
      mixedCoeff p 0 0+η*(mixedCoeff p 1 0*d+mixedCoeff p 0 1)+
      η^2*(mixedCoeff p 2 0*d^2+mixedCoeff p 1 1*d+mixedCoeff p 0 2)+η^3*r := by
  let x:=η*d
  refine ⟨d^3*(p.coeff 0).divX.divX.divX.eval x +
    d^2*(p.coeff 1).divX.divX.eval x+d*(p.coeff 2).divX.eval x+
    p.divX.divX.divX.eval₂ (evalRingHom x) η,?_⟩
  change p.eval₂ (evalRingHom x) η=_
  rw [eval₂_cut3 (evalRingHom x) η p]
  simp only [Polynomial.coe_evalRingHom]
  rw [eval_cut3 (p.coeff 0) x,eval_cut2 (p.coeff 1) x,eval_cut1 (p.coeff 2) x]
  unfold mixedCoeff
  dsimp only [x]
  ring

def secondSlope (p : BiPoly R) (w : R) : R := -w*mixedCoeff p 0 1

def secondBend (p : BiPoly R) (w : R) : R :=
  (-w)*(mixedCoeff p 2 0*(secondSlope p w)^2+
    mixedCoeff p 1 1*secondSlope p w+mixedCoeff p 0 2)

/-- Here d is the already paid first-power displacement. The only
inverse is w, of the first diagonal derivative. No completion,
lift construction, or higher jet enters this statement. -/
theorem bivariate_second_order [IsDomain R] (p : BiPoly R) (η d w : R)
    (puncture : η≠0) (constant : mixedCoeff p 0 0=0)
    (actual : p.eval₂ (evalRingHom (η*d)) η=0)
    (inverse : w*mixedCoeff p 1 0=1) :
    η^3∣η*d-(η*secondSlope p w+η^2*secondBend p w) := by
  let D:=mixedCoeff p 1 0
  let E:=mixedCoeff p 0 1
  let C₂:=mixedCoeff p 2 0
  let B:=mixedCoeff p 1 1
  let A:=mixedCoeff p 0 2
  let Q (z : R):=C₂*z^2+B*z+A
  let s:=secondSlope p w
  let t:=secondBend p w
  have hw : w*D=1 := inverse
  obtain ⟨r,e⟩:=diagonal_second_remainder p η d
  rw [actual,constant,zero_add] at e
  change 0=η*(D*d+E)+η^2*Q d+η^3*r at e
  have corr : η^2∣D*d+E+η*Q d := by
    refine ⟨-r,?_⟩
    apply mul_left_cancel₀ puncture
    linear_combination -e
  obtain ⟨k,hk⟩:=corr
  let k₀:=w*(η*k-Q d)
  have ds : d-s=η*k₀ := by
    change d-(-w*E)=η*(w*(η*k-Q d))
    linear_combination w*hk-d*hw
  have dq : Q d-Q s=(d-s)*(C₂*(d+s)+B) := by
    dsimp only [Q]
    ring
  let k₁:=w*k-w*k₀*(C₂*(d+s)+B)
  have step₂ : d-(s+η*t)=η^2*k₁ := calc
    _=(d-s)+η*w*Q s := by
      change d-(s+η*(-w*Q s))=_
      ring
    _=w*η^2*k-η*w*(Q d-Q s) := by rw [ds];dsimp only [k₀];ring
    _=_ := by rw [dq,ds];dsimp only [k₁];ring
  refine ⟨k₁,?_⟩
  change η*d-(η*s+η^2*t)=η^3*k₁
  linear_combination η*step₂

end RKResearch.Certified.ValuationFiniteJet
