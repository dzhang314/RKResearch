module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericRatiosRead
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentMiddleCross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two actual middle cross denominators on the degree-eight
zero chart. The rear guards reduce to the already paid generic N and
norm D identities; the front denominator is a single quadratic. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4 ZeroGuards

private def zgD1 {R : Type*} [CommRing R] (w : R) :=
  60*w^4+60*w^3+28*w^2+8*w+1
private def zgD2 {R : Type*} [CommRing R] (w : R) :=
  90*w^4+84*w^3+36*w^2+9*w+1
private def zgN1 {R : Type*} [CommRing R] (w : R) :=
  60*(w*(w+1))^2+24*(w*(w+1))+3
private def zgN2 {R : Type*} [CommRing R] (w : R) :=
  90*w^4+168*w^3+108*w^2+27*w+3

private theorem value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

variable {R : Type*} [Field R]

theorem zero_generic_front_cross (t w r : R) (hp : (1031:R)=0)
    (fit : 2*t=w^2) (rfit : 840*(2*w+1)*r= -2*zeroGenericL w) :
    let p:=readPair (e0:Head4 R) ⟨t,w,1,0⟩
    let q:=readPair e0 ⟨-r,0,w,2⟩
    crossDen p q=10752*(240*(w*(w+1))+45) ∧
    crossNum 0 p q=10752*(240*(w*(w+1))+45) := by
  let p:=readPair (e0:Head4 R) ⟨t,w,1,0⟩
  let q:=readPair e0 ⟨-r,0,w,2⟩
  have n840 : (840:R)≠0:=value_live hp _ 502 409 (by norm_num)
  have D : crossDen p q=10752*(240*(w*(w+1))+45):=by
    apply mul_left_cancel₀ n840
    dsimp [p,q]
    norm_num only [crossDen,readPair,Head4.eval,Head4.e0,massMoment]
    unfold zeroGenericL at rfit
    linear_combination 67737600*rfit+420*(67737600*w+40642560)*fit
  have N : crossNum 0 p q=crossDen p q:=by
    simp only [p,q,crossNum,crossDen,strictSlot,readPair,Head4.e0]
    ring
  exact ⟨D,N.trans D⟩

theorem zero_generic_rear_cross_scaled (a t w s : R) (hp : (1031:R)=0)
    (fit : 2*t=w^2) (sfit : planeR w*s=a*planeP w) :
    let p:=readPair (e0:Head4 R) ⟨t,w,1,0⟩
    let q:=readPair ⟨0,s,a,0⟩ ⟨t,w,1,0⟩
    planeR w*crossDen p q=4515840*a*(genericD0 (w*(w+1))-w*genericD1 (w*(w+1))) ∧
    planeR w*crossNum 0 p q= -13547520*a*genericN (w*(w+1)) := by
  let p:=readPair (e0:Head4 R) ⟨t,w,1,0⟩
  let q:=readPair ⟨0,s,a,0⟩ ⟨t,w,1,0⟩
  have n4 : (4:R)≠0:=value_live hp _ 258 1 (by norm_num)
  have D : crossDen p q=188160*(3*s*zgD1 w+a*zgD2 w):=by
    apply mul_left_cancel₀ n4
    dsimp [p,q]
    norm_num only [crossDen,readPair,Head4.eval,Head4.e0,massMoment,zgD1,zgD2]
    linear_combination (s*(135475200*(2*t+w^2)+2*(67737600*w+9031680))+
      a*(67737600*(2*t+w^2)+2*(31610880*w+4515840)))*fit
  have N : crossNum 0 p q= -188160*(3*s*zgN1 w+a*zgN2 w):=by
    apply mul_left_cancel₀ n4
    dsimp [p,q]
    norm_num only [crossNum,strictSlot,readPair,Head4.eval,Head4.e0,massMoment,zgN1,zgN2]
    linear_combination (s*(-135475200*(2*t+w^2)+2*(-135475200*w-49674240))+
      a*(-67737600*(2*t+w^2)+2*(-63221760*w-22579200)))*fit
  have dsum : 3*planeP w*zgD1 w+planeR w*zgD2 w=
      24*(genericD0 (w*(w+1))-w*genericD1 (w*(w+1))):=by
    unfold planeP planeR zgD1 zgD2 genericD0 genericD1
    ring
  have nsum : 3*planeP w*zgN1 w+planeR w*zgN2 w=
      72*genericN (w*(w+1)):=by
    unfold planeP planeR zgN1 zgN2 genericN
    ring
  constructor
  · calc
      planeR w*crossDen p q=188160*(3*(planeR w*s)*zgD1 w+a*planeR w*zgD2 w):=by rw [D];ring
      _=188160*a*(3*planeP w*zgD1 w+planeR w*zgD2 w):=by rw [sfit];ring
      _=_:=by rw [dsum];ring
  · calc
      planeR w*crossNum 0 p q= -188160*(3*(planeR w*s)*zgN1 w+a*planeR w*zgN2 w):=by rw [N];ring
      _= -188160*a*(3*planeP w*zgN1 w+planeR w*zgN2 w):=by rw [sfit];ring
      _=_:=by rw [nsum];ring

theorem zero_generic_rear_cross_live (a t w s : R) (hp : (1031:R)=0) (na : a≠0)
    (fit : 2*t=w^2) (root : genericG (w*(w+1))=0)
    (sfit : planeR w*s=a*planeP w) :
    let p:=readPair (e0:Head4 R) ⟨t,w,1,0⟩
    let q:=readPair ⟨0,s,a,0⟩ ⟨t,w,1,0⟩
    crossDen p q≠0 ∧ crossNum 0 p q≠0 := by
  let z:=w*(w+1)
  have dLive : genericD0 z-w*genericD1 z≠0:=by
    have identity : genericNormD z=(genericD0 z-w*genericD1 z)*(genericD0 z+(w+1)*genericD1 z):=by
      unfold genericNormD z
      ring
    intro h
    apply generic_normD_ne z hp root
    rw [identity,h,zero_mul]
  have nD : (4515840:R)≠0:=value_live hp _ 842 3688009 (by norm_num)
  have nN : (13547520:R)≠0:=value_live hp _ 968 12719689 (by norm_num)
  obtain ⟨D,N⟩:=zero_generic_rear_cross_scaled a t w s hp fit sfit
  constructor
  · intro gone
    rw [gone,mul_zero] at D
    exact mul_ne_zero (mul_ne_zero nD na) dLive D.symm
  · intro gone
    rw [gone,mul_zero] at N
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr nN) na) (generic_n_ne z hp root) N.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
