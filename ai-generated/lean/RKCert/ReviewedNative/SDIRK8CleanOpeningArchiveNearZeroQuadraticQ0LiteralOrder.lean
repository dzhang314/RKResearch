module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticQ0FirstRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticQ0Head
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The actual first primitive q0 entry is nonzero at the
simple quadratic ordinate, for all three signed Taylor samples.
The repeated ordinate is not substituted for the literal jet. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0 (a2 rearGuard)
open ArchiveQ0.ExteriorPencil.ConstantColumns (wScale)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_simple_q0_has_order_one (a b w : K) (ha : a^2=2) (hb : b^2=3) :
    let V := quadraticJetCentre b (quadraticLiteralJet a b)+C w*(X:K[X])^19
    let q := archiveSectionCofactors (X:K[X]) (C (1+a)) V 0
    q.coeff 0=0 ∧ q.coeff 1≠0 := by
  dsimp only
  refine ⟨actual_quadratic_q0_constant_zero a b w ha hb (quadraticLiteralJet a b),?_⟩
  let u : K := 1+a
  let c : K := (3+b)/2
  let eta := quadraticSimpleOrdinate b
  let U : K[X] := C u
  let V : K[X] := quadraticJetCentre b (quadraticLiteralJet a b)+C w*(X:K[X])^19
  change (archiveSectionCofactors (X:K[X]) U V 0).coeff 1≠0
  have uRel : u^2-2*u-1=0 := by unfold u; linear_combination ha
  have cRel : 2*c^2-6*c+3=0 := by unfold c; linear_combination (1/2:K)*hb
  have u0 : u≠0 := by intro h; rw [h] at uRel; norm_num at uRel
  have u1 : u≠1 := by intro h; rw [h] at uRel; norm_num at uRel
  have u2 : u≠2 := by intro h; rw [h] at uRel; norm_num at uRel
  have c0 : c≠0 := by intro h; rw [h] at cRel; norm_num at cRel
  have c1 : c≠1 := by intro h; rw [h] at cRel; norm_num at cRel
  have c2 : c≠2 := by intro h; rw [h] at cRel; norm_num at cRel
  have gu := unrestricted_scalar_guards u u0 u1 u2
  have gc := unrestricted_scalar_guards c c0 c1 c2
  let e:=evalRingHom (0:K)
  have eU : e U=u := eval_C
  have eV : e V=c := by simp [e,V,quadraticJetCentre,c]
  have V0 : V.coeff 0=c := by rw [coeff_zero_eq_eval_zero]; exact eV
  have V1 : V.coeff 1=eta := by
    simp only [V,quadraticJetCentre,coeff_add,coeff_C_succ,coeff_X_mul,coeff_C_mul_X_pow,
      ite_eq_right (by decide : (1:ℕ)≠19),zero_add,add_zero,eta,quadratic_literal_jet_coeff_zero a b ha hb]
  have live : rearGuard U*rearGuard V≠0 := by
    intro h
    have q := congrArg e h
    simp only [rearGuard,map_mul,map_pow,map_sub,map_one,map_ofNat,map_zero,eU,eV] at q
    exact mul_ne_zero gu.1 gc.1 q
  have wLive : (wScale U*wScale V).coeff 0≠0 := by
    rw [coeff_zero_eq_eval_zero]
    change e (wScale U*wScale V)≠0
    simpa only [wScale,a2,map_mul,map_neg,map_pow,map_sub,map_one,map_ofNat,eU,eV] using
      (mul_ne_zero gu.2 gc.2)
  have read := actual_quadratic_q0_first_read U V b eta hb V0 V1 live wLive
  rw [show U.coeff 0 = u from coeff_C_zero] at read
  change (archiveSectionCofactors (X:K[X]) U V 0).coeff 1=
    -(100352:K)*wScale u*wScale c*quadraticCrossFirst u*(18*(8-12*c)+8*b*eta) at read
  have bLive : b≠0 := by intro h; rw [h] at hb; norm_num at hb
  have dLive : quadraticCrossDiscriminant u≠0 := by
    have step : quadraticCrossDiscriminant u=3-2*a := by
      unfold quadraticCrossDiscriminant u
      linear_combination (2:K)*ha
    rw [step]
    intro h
    have a3 : a=3/2 := by linear_combination -(1/2:K)*h
    rw [a3] at ha
    norm_num at ha
  have crossLive : quadraticCrossFirst u≠0 := by
    unfold quadraticCrossFirst
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr u1)))
      (pow_ne_zero 2 (sub_ne_zero.mpr u2))) dLive
  have bracket : 18*(8-12*c)+8*b*eta=8*b*(eta-(27+15*b)/2) := by
    unfold c
    linear_combination (60:K)*hb
  have bracketLive : 18*(8-12*c)+8*b*eta≠0 := by
    rw [bracket]
    exact mul_ne_zero (mul_ne_zero (by norm_num) bLive)
      (sub_ne_zero.mpr (quadratic_face_ordinates_distinct b hb))
  rw [read]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) gu.2) gc.2) crossLive) bracketLive

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
