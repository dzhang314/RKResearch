module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

@[expose] public section

/-! Small scalar residue guards for the degree-eight reciprocal chart.
These are integer Bezout identities, not enumeration of base-field
points. Hence they apply in arbitrary residue-field extensions. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment.ZeroGuards

variable {R : Type*} [CommRing R]

def genericG (t : R) := 44100*t^4+36000*t^3+11490*t^2+1680*t+94
def genericN (t : R) := 525*t^4+430*t^3+130*t^2+18*t+1
def genericD0 (t : R) := 1575*t^4+1515*t^3+480*t^2+53*t+1
def genericD1 (t : R) := 35*(3*t+1)^2*(5*t+1)
def genericNormD (t : R) := (genericD0 t)^2+
  genericD0 t*genericD1 t-t*(genericD1 t)^2
def deltaGuard (t : R) := 35*t^2+10*t+1
def simpleGuard (t : R) := t*(3*t+1)*(5*t+1)*(4*t+1)*(16*t+3)

def etaA (t : R) := 105*t^2+45*t+1
def etaB (t : R) := 35*(3*t+1)

theorem eta_norm_identity (t : R) :
    4*((etaA t)^2+etaA t*etaB t-t*(etaB t)^2)-genericG t=
      50*(3*t+1)^2*(4*t+1) := by
  unfold etaA etaB genericG
  ring

def planeP (w : R) := -7-45*w-30*w^2+180*w^3+210*w^4
def planeQ (w : R) := 1+16*w+105*w^2+270*w^3+210*w^4
def planeR (w : R) := 45+330*w+720*w^2+480*w^3
def incidenceP (w : R) := planeP w+(1+w)*planeR w
def incidenceQ (w : R) := planeQ w-(1+w)*planeP w

theorem plane_symmetric_G (w : R) :
    (planeP w)^2+planeQ w*planeR w=genericG (w*(w+1)) := by
  unfold planeP planeQ planeR genericG
  ring

private theorem bezout_N (t : R) :
    ((((-322)*t+(22))*t+(-388))*t+(-48))*genericG t+
      ((((242)*t+(-272))*t+(-207))*t+(389))*genericN t=
        1+1031*((((((((-13650)*t+(-10340))*t+(-19605))*t+(-15799))*t+(-5862))*t+(-1120))*t+(-107))*t+(-4)) := by
  unfold genericG genericN
  ring

theorem generic_n_ne [Nontrivial R] (t : R) (characteristic : (1031:R)=0)
    (h : genericG t=0) : genericN t≠0 := by
  intro van
  have e:=bezout_N t
  have bad : (0:R)=1:=by
    simpa only [h,van,mul_zero,zero_add,characteristic,zero_mul,add_zero] using e
  exact zero_ne_one bad

private theorem bezout_NormD (t : R) :
    ((((((((-64)*t+(-454))*t+(222))*t+(-186))*t+(-508))*t+(79))*t+(-74))*t+(406))*genericG t+
      ((((-118)*t+(-195))*t+(493))*t+(-115))*genericNormD t=
        1+1031*((((((((((((-286650)*t+(-1037025))*t+(-186285))*t+(1009020))*t+(931204))*t+(348309))*t+(40106))*t+(2028))*t+(6982))*t+(3224))*t+(547))*t+(33)) := by
  unfold genericG genericNormD genericD0 genericD1
  ring

theorem generic_normD_ne [Nontrivial R] (t : R) (characteristic : (1031:R)=0)
    (h : genericG t=0) : genericNormD t≠0 := by
  intro van
  have e:=bezout_NormD t
  have bad : (0:R)=1:=by
    simpa only [h,van,mul_zero,zero_add,characteristic,zero_mul,add_zero] using e
  exact zero_ne_one bad

private theorem bezout_Delta (t : R) :
    ((-323)*t+(-228))*genericG t+
      ((((-265)*t+(-194))*t+(89))*t+(-218))*deltaGuard t=
        1+1031*((((((-13825)*t+(-21040))*t+(-11560))*t+(-3074))*t+(-403))*t+(-21)) := by
  unfold genericG deltaGuard
  ring

theorem generic_delta_ne [Nontrivial R] (t : R) (characteristic : (1031:R)=0)
    (h : genericG t=0) : deltaGuard t≠0 := by
  intro van
  have e:=bezout_Delta t
  have bad : (0:R)=1:=by
    simpa only [h,van,mul_zero,zero_add,characteristic,zero_mul,add_zero] using e
  exact zero_ne_one bad

private theorem bezout_Simple (t : R) :
    (((((61)*t+(-84))*t+(150))*t+(511))*t+(-340))*genericG t+
      ((((-418)*t+(-231))*t+(-145))*t+(-194))*simpleGuard t=
        1+1031*(((((((((2220)*t+(-2056))*t+(3684))*t+(25851))*t+(4605))*t+(-6011))*t+(-2953))*t+(-508))*t+(-31)) := by
  unfold genericG simpleGuard
  ring

theorem generic_simple_ne [Nontrivial R] (t : R) (characteristic : (1031:R)=0)
    (h : genericG t=0) : simpleGuard t≠0 := by
  intro van
  have e:=bezout_Simple t
  have bad : (0:R)=1:=by
    simpa only [h,van,mul_zero,zero_add,characteristic,zero_mul,add_zero] using e
  exact zero_ne_one bad

private theorem bezout_Incidence (w : R) :
    (((((-136)*w+(246))*w+(355))*w+(-318))*w+(400))*incidenceP w+
      ((((-5)*w+(508))*w+(64))*w+(291))*incidenceQ w=
        1+1031*(((((((((-90)*w+(-120))*w+(330))*w+(450))*w+(312))*w+(422))*w+(366))*w+(136))*w+(17)) := by
  unfold incidenceP incidenceQ planeP planeQ planeR
  ring

theorem incidence_q_ne [Nontrivial R] (w : R) (characteristic : (1031:R)=0)
    (h : incidenceP w=0) : incidenceQ w≠0 := by
  intro van
  have e:=bezout_Incidence w
  have bad : (0:R)=1:=by
    simpa only [h,van,mul_zero,zero_add,characteristic,zero_mul,add_zero] using e
  exact zero_ne_one bad

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment.ZeroGuards
