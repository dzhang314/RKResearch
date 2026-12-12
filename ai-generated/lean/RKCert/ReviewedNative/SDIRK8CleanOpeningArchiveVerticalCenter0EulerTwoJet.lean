module

public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A cleared, scalar order-two transport for a pair of consecutive
Euler shifts. The square-zero and cubic-zero tests are identities
inside the relevant coefficient ring, not identifications of the
original diagonal with the formal candidate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TwoJet
open Polynomial hiding C

variable {R : Type*} [CommRing R]

private theorem eval_cut (p : R[X]) (x : R) :
    p.eval x=p.coeff 0+x*p.divX.eval x := by
  calc
    _=(X*p.divX+Polynomial.C (p.coeff 0)).eval x :=
      congrArg (fun f : R[X]=>f.eval x) (X_mul_divX_add p).symm
    _=_ := by
      simp only [eval_add,eval_mul,eval_X,eval_C]
      exact add_comm _ _

private theorem eval_cut_three (p : R[X]) (x : R) :
    p.eval x=p.coeff 0+x*p.coeff 1+x^2*p.coeff 2+x^3*p.divX.divX.divX.eval x := by
  rw [eval_cut p x,eval_cut p.divX x,eval_cut p.divX.divX x]
  simp only [coeff_divX]
  ring

private theorem eval_taylor_cube_zero (p : R[X]) (a t : R) (nil : t^3=0) :
    p.eval (t+a)=p.eval a+t*p.derivative.eval a+t^2*(hasseDeriv 2 p).eval a := by
  calc
    _=(taylor a p).eval t := (taylor_eval a p t).symm
    _=_ := by
      rw [eval_cut_three (taylor a p) t,taylor_coeff_zero,taylor_coeff_one,taylor_coeff,
        nil,zero_mul,add_zero]

private theorem derivative_twice (P : R[X]) :
    P.derivative.derivative=Polynomial.C (2:R)*hasseDeriv 2 P := by
  have e:=DFunLike.congr_fun (hasseDeriv_comp (R:=R) 1 1) P
  change hasseDeriv 1 (hasseDeriv 1 P)=(2:ℕ) • hasseDeriv 2 P at e
  calc
    _=hasseDeriv 2 P+hasseDeriv 2 P := by
      simpa only [hasseDeriv_one',two_nsmul] using e
    _=_ := by
      rw [show (2:R)=1+1 from one_add_one_eq_two.symm]
      simp only [map_add,map_one,add_mul,one_mul]

/-- The truncated reciprocal trajectory. Evaluation at the actual
puncture is only a candidate, until its gate defect is paid. -/
def twoJetPoint (a η : R) : R := a+η*a^2+η^2*a^3

/-- The common diagonal action transports all sides through order two.
The first and second lower shifts must have the displayed signs.
Only an inverse of two is used; a need not be a unit. -/
theorem euler_scalar_two_jet (A B C : R[X]) (a w half η : R)
    (inv : (2:R)*half=1) (nil : η^3=0)
    (eulerA : X*A.derivative=Polynomial.C w*A-B)
    (eulerB : X*B.derivative=Polynomial.C (w-1)*B-C) :
    let g:=twoJetPoint a η
    A.eval g+η*g*B.eval g+half*η^2*g^2*C.eval g=
      (1+w*a*η+half*w*(w+1)*a^2*η^2)*A.eval a := by
  let a₀:=A.eval a
  let a₁:=A.derivative.eval a
  let a₂:=(hasseDeriv 2 A).eval a
  let b₀:=B.eval a
  let b₁:=B.derivative.eval a
  let b₂:=(hasseDeriv 2 B).eval a
  let c₀:=C.eval a
  let c₁:=C.derivative.eval a
  let c₂:=(hasseDeriv 2 C).eval a
  have eA : a*a₁=w*a₀-b₀ := by
    change a*A.derivative.eval a=w*A.eval a-B.eval a
    simpa only [eval_mul,eval_sub,eval_X,eval_C] using
      congrArg (fun p : R[X]=>p.eval a) eulerA
  have eB : a*b₁=(w-1)*b₀-c₀ := by
    change a*B.derivative.eval a=(w-1)*B.eval a-C.eval a
    simpa only [eval_mul,eval_sub,eval_X,eval_C] using
      congrArg (fun p : R[X]=>p.eval a) eulerB
  have ed : a₁+a*(2*a₂)=w*a₁-b₁ := by
    change A.derivative.eval a+a*(2*(hasseDeriv 2 A).eval a)=
      w*A.derivative.eval a-B.derivative.eval a
    simpa only [derivative_mul,derivative_X,derivative_C,derivative_sub,one_mul,zero_mul,zero_add,
      derivative_twice A,eval_add,eval_mul,eval_sub,eval_X,eval_C] using
      congrArg (fun p : R[X]=>p.derivative.eval a) eulerA
  have dd : 2*a^2*a₂=w*(w-1)*a₀-2*(w-1)*b₀+c₀ := by
    linear_combination a*ed+(w-1)*eA-eB
  have one : a^2*a₁+a*b₀=w*a*a₀ := by
    linear_combination a*eA
  have two : a^3*a₁+a^4*a₂+a^2*b₀+a^3*b₁+half*a^2*c₀=
      half*w*(w+1)*a^2*a₀ := by
    linear_combination a^2*eA+a^2*eB+half*a^2*dd-
      a^2*(a^2*a₂+w*a₀+(w-1)*b₀-c₀)*inv
  let t:=η*(a^2+η*a^3)
  have tSq : t^2=η^2*a^4 := by
    dsimp only [t]
    linear_combination (2*a^5+η*a^6)*nil
  have tCube : t^3=0 := by
    dsimp only [t]
    rw [mul_pow,nil,zero_mul]
  have qt : η*t=η^2*a^2 := by
    dsimp only [t]
    linear_combination a^3*nil
  have qtt : η*t^2=0 := by
    rw [tSq]
    linear_combination a^4*nil
  have qqt : η^2*t=0 := by
    dsimp only [t]
    linear_combination (a^2+η*a^3)*nil
  have point : twoJetPoint a η=t+a := by
    dsimp only [twoJetPoint,t]
    ring
  have rA : A.eval (t+a)=a₀+η*(a^2*a₁)+η^2*(a^3*a₁+a^4*a₂) := by
    rw [eval_taylor_cube_zero A a t tCube,tSq]
    change a₀+t*a₁+η^2*a^4*a₂=_
    dsimp only [t]
    ring
  have rB : η*(t+a)*B.eval (t+a)=η*a*b₀+η^2*(a^2*b₀+a^3*b₁) := by
    rw [eval_taylor_cube_zero B a t tCube]
    change η*(t+a)*(b₀+t*b₁+t^2*b₂)=_
    calc
      _=η*a*b₀+(η*t)*(b₀+a*b₁)+(η*t^2)*(b₁+a*b₂+t*b₂) := by ring
      _=_ := by rw [qt,qtt];ring
  have rC : half*η^2*(t+a)^2*C.eval (t+a)=half*η^2*a^2*c₀ := by
    rw [eval_taylor_cube_zero C a t tCube]
    change half*η^2*(t+a)^2*(c₀+t*c₁+t^2*c₂)=_
    calc
      _=half*η^2*a^2*c₀+(η^2*t)*
        (half*((t+2*a)*c₀+(t+a)^2*(c₁+t*c₂))) := by ring
      _=_ := by rw [qqt,zero_mul,add_zero]
  dsimp only
  rw [point,rA,rB,rC]
  change _=(1+w*a*η+half*w*(w+1)*a^2*η^2)*a₀
  linear_combination η*one+η^2*two

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TwoJet
