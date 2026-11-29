module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact scale-free scalar identities of the first-polar cubic branch.
These do not assert (or introduce as axioms) the physical interpolation
bridge. They are respectively the fourth, fifth, and golden sixth gates. -/
namespace RKResearch.Certified.Graded.DIRK13CubicScalar

noncomputable section

def D (s m : ℝ) := s^2-6*m
def E (s m : ℝ) := s^2-5*m
def T (s m : ℝ) := 5*s^2-24*m
def R (s m : ℝ) := s^2-3*m

def S4 (x t y : ℝ) : ℝ := y*(y-x)*(y-t)
def JS4 (s m y : ℝ) : ℝ := y^2*(3*y^2-4*s*y+6*m)/12
def C4 (s m y : ℝ) : ℝ := y^3*(3*y^2-5*s*y+10*m)/60
def K4 (x t u y : ℝ) : ℝ := (2*t-x)*(y-u)/(2*(u-x))
def H4 (x t u y : ℝ) : ℝ :=
  -(y-u)*((4*t^2-13*x*t+4*x^2)*y+x*t*(t+x))/(10*(t-2*x)*(u-x))
def L4 (x t u y : ℝ) : ℝ :=
  (y-u)*(3*D (x+t) (x*t)*y+t^3+x^3)/(6*(t-2*x)*(2*t-x))
def p4 (x t u y : ℝ) : ℝ :=
  (u-x)*y*(R (x+t) (x*t)*y-x*t*(t+x))/(6*(2*t-x))
def Jp4 (x t u y : ℝ) : ℝ :=
  (u-x)*y^2*(2*R (x+t) (x*t)*y-3*x*t*(t+x))/(36*(2*t-x))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
theorem fourth_square (x t u y : ℝ) (a : t-2*x≠0) (b : 2*t-x≠0) (h : u-x≠0) :
    (JS4 (x+t) (x*t) y*H4 x t u y+C4 (x+t) (x*t) y*K4 x t u y)*
      ((y-u)*C4 (x+t) (x*t) y-p4 x t u y*H4 x t u y)-
    S4 x t y*(C4 (x+t) (x*t) y*L4 x t u y*H4 x t u y-Jp4 x t u y*(H4 x t u y)^2)=
    (y^2*(y-x)*(y-t)*(y-u)*(D (x+t) (x*t)*y+x*t*(x+t)))^2/
      (200*(t-2*x)^2*(2*t-x)*(u-x)) := by
  unfold JS4 H4 C4 K4 p4 S4 L4 Jp4 D R
  generalize e0 : t-2*x=f
  generalize e1 : 2*t-x=k
  generalize e2 : u-x=t0
  have f0 : f≠0 := by rwa [←e0]
  have k0 : k≠0 := by rwa [←e1]
  have t00 : t0≠0 := by rwa [←e2]
  field_simp [f0,k0,t00]
  simp only [←e0,←e1]
  ring

theorem fourth_head_cross (s m y : ℝ) (clock : D s m*y+m*s=0) :
    (D s m)^2*(3*y^2-5*s*y+10*m)=3*m*E s m*T s m := by
  unfold D E T at *
  linear_combination (3*(s^2-6*m)*y-3*m*s-5*s*(s^2-6*m))*clock

/-- A genuine quadratic gate survives at the fourth clock when the
linear profile relation is identically zero. -/
theorem fourth_golden_head (s m B h u G : ℝ) (b : B≠0) (hn : h≠0) (su : s-u≠0) :
    (s^2*m/12+G*(B*(s-u)/(2*h)))*((s-u)*G-h*m*s^2/(6*B))-
      (s*m)*(G*(-(s-u)*s/6)-h*m*s^3/(36*B))=
    (B*(s-u)^2/(2*h))*(G+h*m*s^2/(6*B*(s-u)))^2 := by
  generalize z : s-u=q
  have q0 : q≠0 := by rwa [←z]
  field_simp [b,hn,q0]
  ring

def pureNumer (s m y : ℝ) :=
  2*D s m*y^3-3*s*(D s m-m)*y^2-30*m^2*y+10*s*m^2
def mixNumer (s m y : ℝ) :=
  s*R s m*y^2-10*m*R s m*y+10*s*m^2
def Hnumer (s m y : ℝ) :=
  2*(5*s^2-27*m)*D s m*(s^2-4*m)*y^2+
  3*m*s*(168*m^2-69*m*s^2+7*s^4)*y+2*m^2*s^2*(2*s^2-9*m)
def Lnumer (s m y : ℝ) :=
  10*(D s m)^3*y^2-m*s*(13*s^2-72*m)*R s m*y-2*m^2*s^2*R s m

/-- Numerator of the entire fifth determinant after the common paid
factor Y³(Y−u) has been taken out. -/
theorem fifth_numer (s m y : ℝ) :
    pureNumer s m y*Lnumer s m y+mixNumer s m y*Hnumer s m y=
      20*D s m*(y^2-s*y+m)*(D s m*y+m*s)^3 := by
  unfold pureNumer mixNumer Hnumer Lnumer D R
  ring

def nextLinear (s m y : ℝ) := 3*(s^2-4*m)*y-4*m*s
def q1 (s m y : ℝ) :=
  -(R s m)*(12*y*m*s-2*y*s^3+120*m^2-41*m*s^2+3*s^4)
def q2 (s m y : ℝ) :=
  R s m*(-12*y*m*s+3*y*s^3+120*m^2-26*m*s^2)

theorem fifth_prem_first (s m y : ℝ) :
    (s*R s m)^2*pureNumer s m y-q1 s m y*mixNumer s m y=
      -10*m*D s m*E s m*R s m*nextLinear s m y := by
  unfold pureNumer mixNumer q1 D E R nextLinear
  ring

theorem fifth_prem_second (s m y : ℝ) :
    (3*(s^2-4*m))^2*mixNumer s m y-q2 s m y*nextLinear s m y=
      -2*m^2*s^3*(7*s^2-36*m) := by
  unfold mixNumer q2 R nextLinear
  ring

theorem generic_polar_return_forces_fourth {s m u y : ℝ}
    (s0 : s≠0) (m0 : m≠0) (d0 : D s m≠0) (e0 : E s m≠0) (r0 : R s m≠0)
    (pure : pureNumer s m u=0) (mix : mixNumer s m u=0) (clock : D s m*y+m*s=0) :
    u=y := by
  have e := fifth_prem_first s m u
  rw [pure,mix,mul_zero,mul_zero,sub_self] at e
  have dep : (-10)*m*D s m*E s m*R s m≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) m0) d0) e0) r0
  have L0 := (mul_eq_zero.mp e.symm).resolve_left dep
  have b := fifth_prem_second s m u
  rw [mix,L0,mul_zero,mul_zero,sub_self] at b
  have N0 : (-2)*m^2*s^3≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 m0)) (pow_ne_zero 3 s0)
  have e2 := (mul_eq_zero.mp b.symm).resolve_left N0
  have one : 6*u=7*s := by
    apply mul_left_cancel₀ m0
    unfold nextLinear at L0
    linear_combination (7/4:ℝ)*L0-(3/4:ℝ)*u*e2
  have two : 6*y=7*s := by
    apply mul_left_cancel₀ m0
    unfold D at clock
    linear_combination -7*clock+y*e2
  linear_combination (one-two)/6

private theorem gold_m {s m : ℝ} (e : E s m=0) : m=s^2/5 := by
  unfold E at e
  linear_combination -e/5

theorem golden_pure_numer (s m y : ℝ) (e : E s m=0) :
    pureNumer s m y=2*m*(s-y)^3 := by
  rw [gold_m e]
  unfold pureNumer D
  ring

theorem golden_head_numer (s m y : ℝ) (e : E s m=0) :
    Hnumer s m y=2*m^3*(2*y-s)*(y-s) := by
  rw [gold_m e]
  unfold Hnumer D
  ring

def Sgold (s m y : ℝ) := y*(y-s)*(y^2-s*y+m)
def JSgold (s m y : ℝ) := y^2*(y-s)*(y^2/5-3*s*y/10+m/2)
def Cgold (s y : ℝ) := y^3*(y-s)^3/30
def Kgold (s B h u y : ℝ) := 3*B*(y-u)*(y-s)/(5*h)
def Hgold (s B h u y : ℝ) := B*(y-u)*(y-s)*(2*y-s)/(5*h)
def Lgold (s u y : ℝ) := (y-u)*(y-s)*(s/2-y)
def pgold (s m B h y : ℝ) := h*m*y*(y-s)*(2*y-s)/(6*B)
def Jpgold (s m B h y : ℝ) := h*m*y^2*(y-s)^2/(12*B)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- Exact sixth square in the golden doubled chart; no prior tap or
division by the present scalar or head is a premise. -/
theorem golden_sixth (s m B h u y : ℝ) (e : E s m=0) (bn : B≠0) (hn : h≠0) :
    (JSgold s m y*Hgold s B h u y+Cgold s y*Kgold s B h u y)*
      ((y-u)*(y-s)*Cgold s y-pgold s m B h y*Hgold s B h u y)-
      Sgold s m y*(Cgold s y*Lgold s u y*Hgold s B h u y-
        Jpgold s m B h y*(Hgold s B h u y)^2)=
      B/(60*h)*y^4*(y^2-s*y+m)^2*(y-u)^2*(y-s)^6 := by
  rw [gold_m e]
  unfold JSgold Hgold Cgold Kgold pgold Sgold Lgold Jpgold
  field_simp [bn,hn]
  ring

#print axioms fourth_square
#print axioms fourth_golden_head
#print axioms fifth_numer
#print axioms generic_polar_return_forces_fourth
#print axioms golden_sixth

end
end RKResearch.Certified.Graded.DIRK13CubicScalar
