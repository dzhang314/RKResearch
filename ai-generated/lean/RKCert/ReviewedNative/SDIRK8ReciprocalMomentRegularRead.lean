module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentTrace
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentSlots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The reciprocal regular pencil uses a common scalar and one factor
x on each hopped boundary leg. Its strict middle slot contributes one
additional x. The scale is kept exact before invoking support. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open IntegralWord ShiftedWords DepthEight.Accelerated

inductive Central
  | mass
  | clock
  | strict

variable {R : Type*} [CommRing R]

def regularOption (a : R) : Bool→Option R
  | false=>none
  | true=>some a

def outerScale (x : R) : Bool→R
  | false=>x
  | true=>1

def centralWord : Central→List (Option R)
  | .mass=>[]
  | .clock=>[some 0]
  | .strict=>[none]

def centralScale (x : R) : Central→R
  | .mass=>1
  | .clock=>1
  | .strict=>x

def centralValue (x : R) (p : Read3 R) : Central→R
  | .mass=>p.m
  | .clock=>p.c
  | .strict=>strictSlot x p

def regularLeft (x u a : R) (j : Bool) : Head4 R :=
  leftStep x (affine (regularOption a j)) (signedHead x u)

def regularRight (x v d : R) (i : Bool) : Head4 R :=
  rightStep x (affine (regularOption d i)) (signedHead x v)

def regularWord (a d : R) (i j : Bool) (m : Central) : List (Option R) :=
  regularOption a j::(centralWord m++[regularOption d i])

def commonScale (x : R) := (161280:R)*x^10

theorem regular_word_budget (a d : R) (i j : Bool) (m : Central) :
    (regularWord a d i j m).length≤3 := by
  cases m
  all_goals simp [regularWord,centralWord]

theorem regular_hop_scale (x a d : R) (i j : Bool) (m : Central) :
    x^(hopCount ((regularWord a d i j m).map affine))=
      outerScale x i*outerScale x j*centralScale x m := by
  cases m <;> cases i <;> cases j
  all_goals norm_num [regularWord,regularOption,centralWord,hopCount,affine,
    outerScale,centralScale]
  all_goals ring

variable {K : Type*} [Field K] [CharZero K]

theorem reciprocal_trace_scaled (g x u v : K) (hx : x*g=1)
    (w : List (Option K)) (budget : w.length≤3) :
    leftEval (signedHead x u)
      (reciprocalApply x (w.map affine) (signedHead x v).eval)=
      commonScale x*x^(hopCount (w.map affine))*
        trace g (g*u) (g*v) (w.map (markCode g)) := by
  have ng : g≠0:=by
    intro h
    exact zero_ne_one (by simpa only [h,mul_zero] using hx)
  have h6 : g^6*x^6=1:=by
    rw [←mul_pow,mul_comm g x,hx,one_pow]
  have h:=reciprocal_moment_trace g x u v hx w budget
  apply mul_left_cancel₀ (pow_ne_zero 6 ng)
  rw [h,pow_add]
  unfold commonScale
  linear_combination -((161280:K)*x^4*x^(hopCount (w.map affine))*
    trace g (g*u) (g*v) (w.map (markCode g)))*h6

/-- One normalized scalar entry. This statement concerns the literal
trace, without assuming any particular clock rank or leg live value. -/
theorem regular_read_scaled (g x u v a d : K) (hx : x*g=1)
    (i j : Bool) (m : Central) :
    centralValue x (readPair (regularLeft x u a j) (regularRight x v d i)) m=
      commonScale x*outerScale x i*outerScale x j*centralScale x m*
        trace g (g*u) (g*v) ((regularWord a d i j m).map (markCode g)) := by
  have h:=reciprocal_trace_scaled g x u v hx (regularWord a d i j m)
    (regular_word_budget a d i j m)
  have slots : leftEval (signedHead x u)
      (reciprocalApply x ((regularWord a d i j m).map affine) (signedHead x v).eval)=
      centralValue x (readPair (regularLeft x u a j) (regularRight x v d i)) m := by
    cases m
    · exact slots_mass x (affine (regularOption a j)) (affine (regularOption d i))
        (signedHead x u) (signedHead x v) rfl rfl
    · exact slots_clock x (affine (regularOption a j)) (affine (regularOption d i))
        (signedHead x u) (signedHead x v) rfl rfl
    · exact slots_strict x (affine (regularOption a j)) (affine (regularOption d i))
        (signedHead x u) (signedHead x v) rfl rfl
  rw [slots,regular_hop_scale] at h
  simpa only [mul_assoc] using h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
