module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotActual
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticFaceUnit
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Restore the known factor X^3 on the signed bare r2 read.
Use a polynomial divisibility implication from 29 to 32 slots,
not cancellation or a homomorphism from the shorter quotient.
The checked bare tape is not compared with the outside target. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (rearGuard)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

private def r2FullGuardTape : QuadraticTimeTapes :=
  quadraticR2GuardTape (quadraticW0Den:ℤ) quadraticW0PaidRemainders

private theorem r2_quartic {K : Type*} [Field K] [CharZero K] (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (a+b)^4=10*(a+b)^2-1 := by
  have h:=biquad_modulus_vanishes a b ha hb
  simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
    eval₂_ofNat,eval₂_one,map_ofNat] at h
  linear_combination h

private theorem r2_map_quartic {K S : Type*} [CommRing K] [CommRing S] (m : K[X]→+*S)
    (z : K) (hz : z^4=10*z^2-1) :
    (m (C z))^4=10*(m (C z))^2-1 := by
  let f:=m.comp (C:K→+*K[X])
  have e:=congrArg f hz
  simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,f,RingHom.comp_apply] using e

private theorem r2_guard_full_read {R : Type*} [CommRing R] (t z : R) :
    quadraticTapeRead t z r2FullGuardTape=
      quadraticSharedGuard (quadraticW0Den:R) (fun i=>quadraticTapeRead t z (quadraticW0PaidRemainders i)) := by
  unfold r2FullGuardTape
  have h:=quadratic_r2_guard_read t z (quadraticW0Den:ℤ) quadraticW0PaidRemainders
  rw [Int.cast_natCast] at h
  exact h

private theorem r2_restore_time {K : Type*} [CommRing K] (z : K) (hz : z^4=10*z^2-1) :
    let m:=i38JetMk K 31
    let t:=m X
    let w:=m (C z)
    t^3*quadraticTapeRead t w quadraticW0R2BareCheckedTape=
      t^3*(quadraticTapeRead t w quadraticW0R2AffineLiteral*quadraticTapeRead t w quadraticW0R2BareD-
        quadraticTapeRead t w r2FullGuardTape*quadraticTapeRead t w quadraticW0R2BareHP) := by
  let read (p : QuadraticTimeTapes):=quadraticTapeRead (X:K[X]) (C z) p
  let B:=read quadraticW0R2BareCheckedTape
  let F:=read quadraticW0R2AffineLiteral*read quadraticW0R2BareD-
    read r2FullGuardTape*read quadraticW0R2BareHP
  let n:=i38JetMk K 28
  let m:=i38JetMk K 31
  have nil : (n X)^29=0 := i38_jet_mk_nil (K:=K) 28
  have g : quadraticTapeRead (n X) (n (C z)) quadraticW0R2Guard29Literal=
      quadraticTapeRead (n X) (n (C z)) r2FullGuardTape := by
    rw [quadratic_w0_r2_guard29_literal_eq,quadratic_w0_r2_guard_read _ _ 29 nil,r2_guard_full_read]
  have eq : n B=n F := by
    simp only [B,F,read,quadratic_tape_map,map_mul,map_sub]
    rw [←g]
    exact quadratic_w0_r2_bare_checked_read (n X) (n (C z)) (r2_map_quartic n z hz) nil
  have h29 : (X:K[X])^29∣B-F := (i38_jet_mk_eq_iff (n:=28) B F).mp eq
  have h32 : (X:K[X])^32∣(X:K[X])^3*B-(X:K[X])^3*F := by
    have e : (X:K[X])^32=(X:K[X])^3*(X:K[X])^29 :=
      pow_add (X:K[X]) 3 29
    rw [←mul_sub,e]
    exact mul_dvd_mul_left ((X:K[X])^3) h29
  have h : m ((X:K[X])^3*B)=m ((X:K[X])^3*F) :=
    (i38_jet_mk_eq_iff (n:=31) _ _).mpr h32
  simpa only [B,F,read,quadratic_tape_map,map_mul,map_pow,map_sub,m] using h

private theorem r2_rear_reads {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead t z quadraticW0R0DotCheckedTape=(8*d^13)*
      Segre.det (normalized t u v 1) (normalized t u v 2) (normalized t u v 3) ∧
    quadraticTapeRead t z r2FullGuardTape=d^6*rearGuard v := by
  let n:=i38JetMk K 32
  let m:=i38JetMk K 31
  let f:=quadraticW0Time32From33 K
  let u : K[X]:=C (1+a)
  let v : K[X]:=quadraticJetCentre b (quadraticLiteralJet a b)
  let z : K[X]:=C (a+b)
  let d : K[X]:=C (quadraticW0Den:K)
  have shorten (p : K[X]) : f (n p)=m p := quadratic_w0_time32_from33_mk p
  have hz : (n z)^4=10*(n z)^2-1 := r2_map_quartic n (a+b) (r2_quartic a b ha hb)
  have D : quadraticTapeRead (n X) (n z) quadraticW0R0DotCheckedTape=
      (8*(n d)^13)*quadraticNormalizedResidual (n X) (n u) (n v) 0 :=
    (quadratic_w0_r0_dot_det_read (n X) (n z) hz (i38_jet_mk_nil (K:=K) 32)).symm.trans
      (actual_quadratic_W0_r0_scaled_read a b ha hb)
  have hd : (quadraticW0Den:I38JetQuotient K 32)=n d :=
    (map_natCast (n.comp (C:K→+*K[X])) quadraticW0Den).symm
  have G : quadraticTapeRead (n X) (n z) r2FullGuardTape=(n d)^6*rearGuard (n v) := by
    rw [r2_guard_full_read,hd]
    exact quadratic_shared_guard_read (n d) (n v) (quadraticW0PaidPowerBank a b)
      (actual_quadratic_w0_paid_power_bank a b ha hb)
  change quadraticTapeRead (m X) (m z) quadraticW0R0DotCheckedTape=
    (8*(m d)^13)*Segre.det (normalized (m X) (m u) (m v) 1)
      (normalized (m X) (m u) (m v) 2) (normalized (m X) (m u) (m v) 3) ∧
    quadraticTapeRead (m X) (m z) r2FullGuardTape=(m d)^6*rearGuard (m v)
  constructor
  · have hread : f (quadraticTapeRead (n X) (n z) quadraticW0R0DotCheckedTape)=
        quadraticTapeRead (m X) (m z) quadraticW0R0DotCheckedTape := by
      rw [quadratic_tape_map,shorten X,shorten z]
    have hscale : f (8*(n d)^13)=8*(m d)^13 := by
      rw [map_mul,map_pow,map_ofNat,shorten d]
    have hzero : f (quadraticNormalizedResidual (n X) (n u) (n v) 0)=
        quadraticNormalizedResidual (m X) (m u) (m v) 0 := by
      rw [quadratic_normalized_residual_map,shorten X,shorten u,shorten v]
    have e : f (quadraticTapeRead (n X) (n z) quadraticW0R0DotCheckedTape)=
        f ((8*(n d)^13)*quadraticNormalizedResidual (n X) (n u) (n v) 0) :=
      congrArg f D
    rw [map_mul,hread,hscale,hzero] at e
    exact e.trans (congrArg (fun w=>(8*(m d)^13)*w)
      (quadratic_normalized_residual_zero_det (m X) (m u) (m v)))
  · have e:=congrArg f G
    simpa only [quadratic_tape_map,map_mul,map_pow,map_sub,map_one,map_ofNat,rearGuard,shorten] using e

private theorem r2_restore_distribute {R : Type*} [CommRing R] (t A D G H : R) :
    t^3*(A*D-G*H)=A*(t^3*D)-G*(t^3*H) := by ring

theorem actual_quadratic_W0_r2_bare_restore {K : Type*} [Field K] [CharZero K] (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    t^3*quadraticTapeRead t z quadraticW0R2BareCheckedTape=
      (8*d^14)*quadraticW0R12PeeledR2 t u v := by
  let m:=i38JetMk K 31
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
  let d:=m (C (quadraticW0Den:K))
  let P:=quadraticTapeRead t z quadraticW0Tape
  let D:=quadraticTapeRead t z quadraticW0R0DotCheckedTape
  let G:=quadraticTapeRead t z r2FullGuardTape
  let H:=quadraticTapeRead t z quadraticW0R12HPDotCheckedTape
  let A:=quadraticTapeRead t z quadraticW0R2AffineLiteral
  let Df:=quadraticTapeRead t z quadraticW0R2BareD
  let Hf:=quadraticTapeRead t z quadraticW0R2BareHP
  have nil : t^32=0 := i38_jet_mk_nil (K:=K) 31
  have hd : (quadraticW0Den:I38JetQuotient K 31)=d :=
    (map_natCast (m.comp (C:K→+*K[X])) quadraticW0Den).symm
  have hp : P=d*v := by
    have h:=congrArg m (actual_quadratic_w0_tape_exact a b ha hb)
    simpa only [quadratic_tape_map,map_mul,t,z,d,v,P] using h
  have hA : A=3*d-P := by
    change quadraticTapeRead t z quadraticW0R2AffineLiteral=_
    rw [quadratic_w0_r2_affine_literal_eq,quadratic_w0_r2_affine_read,hd]
  have rear : D=(8*d^13)*Segre.det (normalized t u v 1) (normalized t u v 2) (normalized t u v 3) ∧
      G=d^6*rearGuard v := r2_rear_reads a b ha hb
  have hH : H=(8*d^8)*Segre.det (normalized t u v 1) (normalized t u v 0) (normalized t u v 3) :=
    actual_quadratic_W0_hp_dot_read_32 a b ha hb
  have lift : t^3*quadraticTapeRead t z quadraticW0R2BareCheckedTape=t^3*(A*Df-G*Hf) :=
    r2_restore_time (a+b) (r2_quartic a b ha hb)
  have hD : D=t^3*Df := quadratic_w0_r2_D_restore t z nil
  have hHp : H=t^3*Hf := quadratic_w0_r2_HP_restore t z
  change t^3*quadraticTapeRead t z quadraticW0R2BareCheckedTape=(8*d^14)*quadraticW0R12PeeledR2 t u v
  calc
    _=t^3*(A*Df-G*Hf) := lift
    _=A*(t^3*Df)-G*(t^3*Hf) := r2_restore_distribute t A Df G Hf
    _=(3*d-P)*D-G*H := by rw [hA,←hD,←hHp]
    _=_ := (quadratic_w0_r12_r2_scaled_dot t u v d P G D H hp rear.2 rear.1 hH).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
