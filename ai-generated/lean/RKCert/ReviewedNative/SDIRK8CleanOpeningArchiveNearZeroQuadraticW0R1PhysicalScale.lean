module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotActual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TapePrefix
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareActualRestore
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Physical sign and outside scale of the original first
residual, before any comparison with its archived target. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (rearGuard)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (i38JetMk i38_jet_mk_nil)

def quadraticW0R12PeeledR1 {R : Type*} [CommRing R] (g u v : R) : R :=
  (3-u)*Segre.det (normalized g u v 1) (normalized g u v 2) (normalized g u v 3)-
    rearGuard u*Segre.det (normalized g u v 0) (normalized g u v 2) (normalized g u v 3)

private theorem r1_peel_arith {R : Type*} [CommRing R] (g u B A E : R) :
    g*B*(-E)+(g*(3-u))*A=g*((3-u)*A-B*E) := by ring

theorem quadratic_w0_r12_r1_peel {R : Type*} [CommRing R] (g u v : R) :
    quadraticNormalizedResidual g u v 1=g*quadraticW0R12PeeledR1 g u v := by
  change g*rearGuard u*(-Segre.det (normalized g u v 0) (normalized g u v 2) (normalized g u v 3))+
      (g*(3-u))*Segre.det (normalized g u v 1) (normalized g u v 2) (normalized g u v 3)=
    g*quadraticW0R12PeeledR1 g u v
  exact r1_peel_arith g u (rearGuard u)
    (Segre.det (normalized g u v 1) (normalized g u v 2) (normalized g u v 3))
    (Segre.det (normalized g u v 0) (normalized g u v 2) (normalized g u v 3))

private theorem r1_const_scales {K : Type*} [CommRing K] (a b : K) (ha : a^2=2) (hb : b^2=3) :
    2*(3-(1+a))=4-((a+b)^3-9*(a+b)) ∧
    2*rearGuard (1+a)=12+4*((a+b)^3-9*(a+b)) := by
  have hw : (a+b)^3-9*(a+b)=2*a := by
    linear_combination (a+3*b)*ha+(3*a+b)*hb
  have hcube : (1+a)^3=7+5*a := by
    linear_combination (a+3)*ha
  have hguard : rearGuard (1+a)=6+4*a := by
    calc
      _=(1+a)^3*a^2*(a-1) := by unfold rearGuard; ring
      _=(7+5*a)*2*(a-1) := by rw [hcube,ha]
      _=_ := by linear_combination 10*ha
  constructor
  · rw [hw]
    ring
  · rw [hw,hguard]
    ring

private theorem r1_distribute {R : Type*} [CommRing R] (t w D H : R) :
    t^3*((4-w)*D+(12+4*w)*H)=(4-w)*(t^3*D)+(12+4*w)*(t^3*H) := by ring

private theorem r1_scaled_arith {R : Type*} [CommRing R] (d u G A E : R) :
    (2*(3-u))*((8*d^13)*A)+(2*G)*(-((8*d^13)*E))=
      (16*d^13)*((3-u)*A-G*E) := by ring

theorem actual_quadratic_W0_r1_linear_scaled_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    let w:=z^3-9*z
    t^3*((4-w)*quadraticTapeRead t z quadraticW0R2BareD+
      (12+4*w)*quadraticTapeRead t z quadraticW0R1BareH)=
      (16*d^13)*quadraticW0R12PeeledR1 t u v := by
  let m:=i38JetMk K 31
  let f:=m.comp (C:K→+*K[X])
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
  let d:=m (C (quadraticW0Den:K))
  let w:=z^3-9*z
  let D:=quadraticTapeRead t z quadraticW0R2BareD
  let H:=quadraticTapeRead t z quadraticW0R1BareH
  have nil : t^32=0 := i38_jet_mk_nil (K:=K) 31
  have hd : quadraticTapeRead t z quadraticW0R0DotCheckedTape=
      (8*d^13)*Segre.det (normalized t u v 1) (normalized t u v 2) (normalized t u v 3) :=
    (r2_rear_reads a b ha hb).1
  have hD : t^3*D=(8*d^13)*Segre.det (normalized t u v 1) (normalized t u v 2) (normalized t u v 3) :=
    (quadratic_w0_r2_D_restore t z nil).symm.trans hd
  have hh : t*quadraticTapeRead t z quadraticW0R12HQDotCheckedTape=
      -((8*d^13)*Segre.det (normalized t u v 0) (normalized t u v 2) (normalized t u v 3)) :=
    actual_quadratic_W0_hq_dot_read_32 a b ha hb
  have hH : t^3*H= -((8*d^13)*Segre.det (normalized t u v 0) (normalized t u v 2) (normalized t u v 3)) :=
    (quadratic_w0_r1_H_restore t z).symm.trans hh
  have Cfg:=r1_const_scales a b ha hb
  have hcut : 2*(3-u)=4-w := by
    have e:=congrArg f Cfg.1
    simpa only [map_mul,map_sub,map_pow,map_ofNat,RingHom.comp_apply,f,u,z,w] using e
  have hg : 2*rearGuard u=12+4*w := by
    have e:=congrArg f Cfg.2
    simpa only [rearGuard,map_mul,map_sub,map_pow,map_add,map_one,map_ofNat,RingHom.comp_apply,f,u,z,w] using e
  change t^3*((4-w)*D+(12+4*w)*H)=(16*d^13)*quadraticW0R12PeeledR1 t u v
  calc
    _=(4-w)*(t^3*D)+(12+4*w)*(t^3*H) := r1_distribute t w D H
    _=_ := by
      rw [hD,hH,←hcut,←hg]
      exact r1_scaled_arith d u (rearGuard u)
        (Segre.det (normalized t u v 1) (normalized t u v 2) (normalized t u v 3))
        (Segre.det (normalized t u v 0) (normalized t u v 2) (normalized t u v 3))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
