module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0EulerThirdScalar
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0EulerTwoJet
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0EulerTwoJet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Third reciprocal scalar transport in a fourth-power-zero
ring. Clearing six avoids all extra inverse assumptions.
This is a generic exact identity, not an actual coefficient read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TwoJet
open Polynomial

variable {R : Type*} [CommRing R]

def thirdEulerPoint (a v : R) : R := twoJetPoint a v+v^3*a^4

private theorem eval_taylor_four_nil (p : R[X]) (a x : R) (nil : x^4=0) :
    p.eval (x+a)=(taylor a p).coeff 0+x*(taylor a p).coeff 1+
      x^2*(taylor a p).coeff 2+x^3*(taylor a p).coeff 3 := by
  let q:=taylor a p
  have h : p.eval (x+a)=q.eval x := (taylor_eval a p x).symm
  rw [h]
  change q.eval x=q.coeff 0+x*q.coeff 1+x^2*q.coeff 2+x^3*q.coeff 3
  rw [eval_cut q x,eval_cut q.divX x,eval_cut q.divX.divX x,eval_cut q.divX.divX.divX x]
  simp only [coeff_divX]
  linear_combination (q.divX.divX.divX.divX.eval x)*nil

theorem euler_scalar_third_jet_cleared (A B C D : R[X]) (a w v : R)
    (nil : v^4=0)
    (eA : X*A.derivative=Polynomial.C w*A-B)
    (eB : X*B.derivative=Polynomial.C (w-1)*B-C)
    (eC : X*C.derivative=Polynomial.C (w-2)*C-D) :
    let g:=thirdEulerPoint a v
    6*A.eval g+6*v*g*B.eval g+3*v^2*g^2*C.eval g+v^3*g^3*D.eval g=
      (6+6*w*a*v+3*w*(w+1)*a^2*v^2+w*(w+1)*(w+2)*a^3*v^3)*A.eval a := by
  let A₀:=(taylor a A).coeff 0
  let A₁:=(taylor a A).coeff 1
  let A₂:=(taylor a A).coeff 2
  let A₃:=(taylor a A).coeff 3
  let B₀:=(taylor a B).coeff 0
  let B₁:=(taylor a B).coeff 1
  let B₂:=(taylor a B).coeff 2
  let B₃:=(taylor a B).coeff 3
  let C₀:=(taylor a C).coeff 0
  let C₁:=(taylor a C).coeff 1
  let C₂:=(taylor a C).coeff 2
  let C₃:=(taylor a C).coeff 3
  let D₀:=(taylor a D).coeff 0
  let D₁:=(taylor a D).coeff 1
  let D₂:=(taylor a D).coeff 2
  let D₃:=(taylor a D).coeff 3
  have Ea0 : a*A₁=w*A₀-B₀ := by
    simpa [A₁,A₀,B₀] using taylor_euler_shift a w A B 0 eA
  have Ea1 : 2*a*A₂=(w-1)*A₁-B₁ := by
    have e:=taylor_euler_shift a w A B 1 eA
    change a*(((1:ℕ):R)+1)*A₂=(w-((1:ℕ):R))*A₁-B₁ at e
    simp only [Nat.cast_one] at e
    linear_combination e
  have Ea2 : 3*a*A₃=(w-2)*A₂-B₂ := by
    have e:=taylor_euler_shift a w A B 2 eA
    change a*(((2:ℕ):R)+1)*A₃=(w-((2:ℕ):R))*A₂-B₂ at e
    simp only [Nat.cast_ofNat] at e
    linear_combination e
  have Eb0 : a*B₁=(w-1)*B₀-C₀ := by
    simpa [B₁,B₀,C₀] using taylor_euler_shift a (w-1) B C 0 eB
  have Eb1 : 2*a*B₂=(w-2)*B₁-C₁ := by
    have e:=taylor_euler_shift a (w-1) B C 1 eB
    change a*(((1:ℕ):R)+1)*B₂=((w-1)-((1:ℕ):R))*B₁-C₁ at e
    simp only [Nat.cast_one] at e
    linear_combination e
  have Ec0 : a*C₁=(w-2)*C₀-D₀ := by
    simpa [C₁,C₀,D₀] using taylor_euler_shift a (w-2) C D 0 eC
  have one : a^2*A₁+a*B₀=w*a*A₀ := by linear_combination a*Ea0
  have two : 6*(a^3*A₁+a^4*A₂+a^2*B₀+a^3*B₁)+3*a^2*C₀=3*w*(w+1)*a^2*A₀ := by
    linear_combination 3*a^3*Ea1+3*a^2*Eb0+3*(w+1)*a^2*Ea0
  have three:=euler_third_coefficient_cleared a w A₀ A₁ A₂ A₃ B₀ B₁ B₂ C₀ C₁ D₀
    Ea0 Ea1 Ea2 Eb0 Eb1 Ec0
  let t:=v*(a^2+v*a^3+v^2*a^4)
  have tx : thirdEulerPoint a v=t+a := by dsimp only [thirdEulerPoint,twoJetPoint,t]; ring
  have t4 : t^4=0 := by dsimp only [t];rw [mul_pow,nil,zero_mul]
  have t2 : t^2=v^2*a^4+2*v^3*a^5 := by
    dsimp only [t]
    linear_combination (3*a^6+2*v*a^7+v^2*a^8)*nil
  have t3 : t^3=v^3*a^6 := by
    rw [pow_succ,t2]
    dsimp only [t]
    linear_combination (3*a^7+3*v*a^8+2*v^2*a^9)*nil
  have vt : v*t=v^2*a^2+v^3*a^3 := by
    dsimp only [t]
    linear_combination a^4*nil
  have vt2 : v*t^2=v^3*a^4 := by
    rw [t2]
    linear_combination (2*a^5)*nil
  have vt3 : v*t^3=0 := by
    rw [t3]
    linear_combination a^6*nil
  have v2t : v^2*t=v^3*a^2 := by
    dsimp only [t]
    linear_combination (a^3+v*a^4)*nil
  have v2t2 : v^2*t^2=0 := by
    rw [t2]
    linear_combination (a^4+2*v*a^5)*nil
  have v3t : v^3*t=0 := by
    dsimp only [t]
    linear_combination (a^2+v*a^3+v^2*a^4)*nil
  have Rₐ : A.eval (t+a)=A₀+v*(a^2*A₁)+v^2*(a^3*A₁+a^4*A₂)+
      v^3*(a^4*A₁+2*a^5*A₂+a^6*A₃) := by
    rw [eval_taylor_four_nil A a t t4]
    change A₀+t*A₁+t^2*A₂+t^3*A₃=_
    rw [t2,t3]
    dsimp only [t]
    ring
  have Rᵦ : v*(t+a)*B.eval (t+a)=v*a*B₀+v^2*(a^2*B₀+a^3*B₁)+
      v^3*(a^3*B₀+2*a^4*B₁+a^5*B₂) := by
    rw [eval_taylor_four_nil B a t t4]
    change v*(t+a)*(B₀+t*B₁+t^2*B₂+t^3*B₃)=_
    calc
      _=v*a*B₀+(v*t)*(B₀+a*B₁)+(v*t^2)*(B₁+a*B₂)+(v*t^3)*(B₂+a*B₃+t*B₃) := by ring
      _=_ := by rw [vt,vt2,vt3];ring
  have readC : v^2*(t+a)^2*C.eval (t+a)=v^2*a^2*C₀+v^3*(2*a^3*C₀+a^4*C₁) := by
    rw [eval_taylor_four_nil C a t t4]
    change v^2*(t+a)^2*(C₀+t*C₁+t^2*C₂+t^3*C₃)=_
    calc
      _=v^2*a^2*C₀+(v^2*t)*(2*a*C₀+a^2*C₁)+
          (v^2*t^2)*(C₀+(t+2*a)*C₁+(t+a)^2*(C₂+t*C₃)) := by ring
      _=_ := by rw [v2t,v2t2];ring
  have readD : v^3*(t+a)^3*D.eval (t+a)=v^3*a^3*D₀ := by
    rw [eval_taylor_four_nil D a t t4]
    change v^3*(t+a)^3*(D₀+t*D₁+t^2*D₂+t^3*D₃)=_
    calc
      _=v^3*a^3*D₀+(v^3*t)*((t^2+3*a*t+3*a^2)*D₀+(t+a)^3*(D₁+t*D₂+t^2*D₃)) := by ring
      _=_ := by rw [v3t,zero_mul,add_zero]
  have atA : A.eval a=A₀ := (taylor_coeff_zero a A).symm
  dsimp only
  rw [tx,atA,Rₐ,show 6*v*(t+a)*B.eval (t+a)=6*(v*(t+a)*B.eval (t+a)) by ring,Rᵦ,
    show 3*v^2*(t+a)^2*C.eval (t+a)=3*(v^2*(t+a)^2*C.eval (t+a)) by ring,readC,readD]
  linear_combination 6*v*one+v^2*two+v^3*three

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TwoJet
