module

public import RKCert.ReviewedNative.SDIRK8ClockTensorQ18WidthFour
public import RKCert.ReviewedNative.SDIRK8EqualOpeningTensorDegree
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! One concrete characteristic-zero coefficient, from the
canonical stock q18 and its exact original outer weight.
No field arithmetic generator or other tensor row is needed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial RegularClock RegularClock.KroneckerSource

variable {K : Type*} [Field K] [CharZero K]

private theorem opening_power_eighteen (a : K) (ha : a^2=2) :
    (1+a)^18=3880899+2744210*a := by
  let u:=1+a
  have h2 : u^2=3+2*a := by unfold u; linear_combination ha
  have h4 : u^4=17+12*a := by
    calc
      _=(u^2)^2 := by ring
      _=_ := by rw [h2]; linear_combination (4:K)*ha
  have h8 : u^8=577+408*a := by
    calc
      _=(u^4)^2 := by ring
      _=_ := by rw [h4]; linear_combination (144:K)*ha
  have h16 : u^16=665857+470832*a := by
    calc
      _=(u^8)^2 := by ring
      _=_ := by rw [h8]; linear_combination (166464:K)*ha
  change u^18=_
  calc
    _=u^16*u^2 := by ring
    _=_ := by rw [h16,h2]; linear_combination (941664:K)*ha

private theorem centre_power_eighteen (b : K) (hb : b^2=3) :
    ((3+b)/2)^18=(19683/512)*(70226+40545*b) := by
  let c:=(3+b)/2
  let v:=2+b
  have hc : c^2=(3/2)*v := by unfold c v; linear_combination (1/4:K)*hb
  have h2 : v^2=7+4*b := by unfold v; linear_combination hb
  have h4 : v^4=97+56*b := by
    calc
      _=(v^2)^2 := by ring
      _=_ := by rw [h2]; linear_combination (16:K)*hb
  have h8 : v^8=18817+10864*b := by
    calc
      _=(v^4)^2 := by ring
      _=_ := by rw [h4]; linear_combination (3136:K)*hb
  have h9 : v^9=70226+40545*b := by
    rw [pow_succ,h8]
    unfold v
    linear_combination (10864:K)*hb
  change c^18=_
  calc
    _=(c^2)^9 := by ring
    _=_ := by rw [hc,mul_pow,h9]; norm_num

/-- Constant term of the actual weighted q18 band after the
first quadratic-centre translation, before substituting W=tY. -/
noncomputable def canonicalQ18QuadShift (u c : K) : (K[X])[X] :=
  let a : (K[X])[X]:=X+C (C (u+c))
  let b : (K[X])[X]:=C (C u)*(X+C (C c))
  b^18*tensorValue (C (X:K[X])) a b [SymmetricSource.q18]

theorem canonical_q18_quadratic_first_exact (a b : K) (ha : a^2=2) (hb : b^2=3) :
    ((canonicalQ18QuadShift (1+a) ((3+b)/2)).coeff 0).coeff 0=
      (255879/8)*(3880899+2744210*a)*(70226+40545*b) := by
  let u:=1+a
  let c:=(3+b)/2
  let f : (K[X])[X]→+*K := (evalRingHom (0:K)).comp (evalRingHom (0:K[X]))
  let l : (K[X])[X]:=X+C (C (u+c))
  let r : (K[X])[X]:=C (C u)*(X+C (C c))
  have fT : f (C (X:K[X]))=0 := by
    simp only [f,RingHom.comp_apply,coe_evalRingHom,eval_C,eval_X]
  have fL : f l=u+c := by
    simp only [f,l,RingHom.comp_apply,coe_evalRingHom,eval_add,eval_X,eval_C,zero_add]
  have fR : f r=u*c := by
    simp only [f,r,RingHom.comp_apply,coe_evalRingHom,eval_mul,eval_add,eval_X,eval_C,zero_add]
  have head : (u*c)^18*tensorValue (0:K) (u+c) (u*c) [SymmetricSource.q18]=(u*c)^18*832 := by
    have h := canonical_q18_width_four_band (0:K) (u+c) (u*c) (by simp)
    simpa only [zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),
      mul_zero,sub_zero,add_zero] using h
  change ((canonicalQ18QuadShift u c).coeff 0).coeff 0=_
  calc
    _=f (canonicalQ18QuadShift u c) := by
      simp only [f,RingHom.comp_apply,coe_evalRingHom,coeff_zero_eq_eval_zero]
    _=(u*c)^18*tensorValue (0:K) (u+c) (u*c) [SymmetricSource.q18] := by
      change f (r^18*tensorValue (C (X:K[X])) l r [SymmetricSource.q18])=_
      rw [map_mul,map_pow,FrontClock.map_tensor,fT,fL,fR]
    _=_ := by
      rw [head,mul_pow,opening_power_eighteen a ha,centre_power_eighteen b hb]
      ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
