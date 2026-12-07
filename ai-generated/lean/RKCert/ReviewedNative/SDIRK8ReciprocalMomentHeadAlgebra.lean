module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Stock-only head algebra for the reciprocal pencil. All definitions and identities are shared by the regular physical read and all center charts; no archive source is imported. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

theorem Head4.eq_fields {p q : Head4 R}
    (h0 : p.h0=q.h0) (h1 : p.h1=q.h1) (h2 : p.h2=q.h2) (h3 : p.h3=q.h3) :
    p=q := by
  cases p
  cases q
  simp_all

def signedHead (x v : R) : Head4 R :=
  ⟨2*v^2*(v-1),-2*v*(2*v-1)*(v-2)*x,2*(v-1)^2*(v-2)*x^2,0⟩

theorem clean_front_head (x u : R) (clean : u^2=1+2*u) :
    signedHead x u=⟨2+6*u,(2-4*u)*x,(4*u-8)*x^2,0⟩ := by
  apply Head4.eq_fields
  · simp only [signedHead]
    linear_combination (2*u+2)*clean
  · simp only [signedHead]
    linear_combination x*(-4*u+2)*clean
  · simp only [signedHead]
    linear_combination x^2*(2*u-4)*clean
  · rfl

theorem Head4.eval_comb (a : R) (p : Head4 R) (b : R) (q : Head4 R) (j : ℕ) :
    (Head4.comb a p b q).eval j=a*p.eval j+b*q.eval j := by
  unfold Head4.comb Head4.eval
  ring

def hopHead (x : R) (p : Head4 R) : Head4 R :=
  Head4.comb x (Head4.shift p) (-1) p

def leftClockHead (p : Head4 R) : Head4 R := ⟨0,p.h0,2*p.h1,3*p.h2⟩

def rightClockHead (p : Head4 R) : Head4 R :=
  ⟨p.h0,p.h1-p.h0,p.h2-2*p.h1,p.h3-3*p.h2⟩

theorem rightClock_eval (p : Head4 R) (last : p.h3=0) (j : ℕ) (budget : j+2<7) :
    (rightClockHead p).eval j=(j+1:ℕ)*p.eval (j+1) := by
  have e0:=moment_clock_shift (R:=R) j 0 (by omega)
  have e1:=moment_clock_shift (R:=R) j 1 (by omega)
  have e2:=moment_clock_shift (R:=R) j 2 budget
  norm_num at e0 e1 e2
  unfold rightClockHead Head4.eval
  rw [last]
  push_cast
  linear_combination -p.h0*e0-p.h1*e1-p.h2*e2

def scaleHead (k : R) (p : Head4 R) : Head4 R :=
  ⟨k*p.h0,k*p.h1,k*p.h2,k*p.h3⟩

def positiveBase (x : R) (p : Head4 R) : Head4 R :=
  Head4.comb 1 p (-x) p.shift

def leftShift (alpha : R) (p : Head4 R) : Head4 R :=
  Head4.comb 1 (leftClockHead p) (-alpha) p.shift

def rightShift (delta : R) (p : Head4 R) : Head4 R :=
  Head4.comb 1 (Head4.comb 1 p (-1) (rightClockHead p)) (-delta) p.shift

def frontHead (x a b : R) : Head4 R := ⟨1,a*x,b*x^2,0⟩
def leftStar (x a b : R) : Head4 R := ⟨0,0,a,2*b*x⟩

theorem clean_normalized_front (x u k : R) (clean : u^2=1+2*u)
    (norm : k*(2+6*u)=1) :
    scaleHead k (signedHead x u)=frontHead x (k*(2-4*u)) (k*(4*u-8)) := by
  rw [clean_front_head x u clean]
  apply Head4.eq_fields
  · exact norm
  · simp only [scaleHead,frontHead]
    ring
  · simp only [scaleHead,frontHead]
    ring
  · simp only [scaleHead,frontHead,mul_zero]

theorem front_shift_split (x a b alpha : R) :
    leftShift alpha (frontHead x a b)=
      Head4.comb x (leftStar x a b) (1-alpha) (Head4.shift (frontHead x a b)) := by
  apply Head4.eq_fields
  all_goals
    simp only [leftShift,leftClockHead,frontHead,leftStar,Head4.comb,Head4.shift]
    ring

def rightRemainder (h : Head4 R) : Head4 R := ⟨0,0,h.h1,2*h.h2⟩

theorem rear_shift_split (delta : R) (h : Head4 R) :
    rightShift delta h=
      Head4.comb (1-delta) h.shift 1 (rightRemainder h) := by
  apply Head4.eq_fields
  all_goals
    simp only [rightShift,rightClockHead,rightRemainder,Head4.comb,Head4.shift]
    ring

/-- The stock-only normalized four-column pencil, before substituting
the actual clean front coefficients and normalized right head. -/
def chartCols (x a b : R) (h rh rz : Head4 R) : FourCols R :=
  zColumns x (positiveBase x (frontHead x a b)) (leftStar x a b)
    (Head4.shift (frontHead x a b)) (positiveBase x h) rh rz

theorem positiveBase_zero (h : Head4 R) : positiveBase 0 h=h := by
  apply Head4.eq_fields
  all_goals simp [positiveBase,Head4.comb]

theorem chartCols_at_zero (a b : R) (h rh rz : Head4 R) :
    chartCols 0 a b h rh rz=zColumns 0 e0 ⟨0,0,a,0⟩ e1 h rh rz := by
  simp [chartCols,positiveBase_zero,frontHead,leftStar,Head4.shift,Head4.e0,Head4.e1]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
