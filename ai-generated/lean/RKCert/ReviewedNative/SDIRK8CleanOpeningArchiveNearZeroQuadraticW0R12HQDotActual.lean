module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HACrossActual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossActual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossActual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0TapeAssembly
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticFaceUnit
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Restore the exact initial time factor on the stripped H dot Q
by polynomial divisibility. Its actual sign is the negative of
the stock (0,2,3) determinant. No target comparison or cancellation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn normalized_map)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

private theorem hq_map_quartic {K S : Type*} [CommRing K] [CommRing S]
    (m : K[X]→+*S) (z : K) (hz : z^4=10*z^2-1) :
    (m (C z))^4=10*(m (C z))^2-1 := by
  let f:=m.comp (C:K→+*K[X])
  have e:=congrArg f hz
  simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,f,RingHom.comp_apply] using e

private theorem hq_dot_map {R S : Type*} [CommRing R] [CommRing S]
    (m : R→+*S) (t z : R) (p q : Fin 3→QuadraticTimeTapes) :
    m (quadraticTimeTapeDot t z p q)=quadraticTimeTapeDot (m t) (m z) p q := by
  simp only [quadraticTimeTapeDot,map_add,map_mul,quadratic_tape_map]

theorem quadratic_w0_r12_hq_dot_restore {K : Type*} [CommRing K] (z : K)
    (hz : z^4=10*z^2-1) :
    let m:=i38JetMk K 31
    let t:=m X
    let w:=m (C z)
    t*quadraticTapeRead t w quadraticW0R12HQDotCheckedTape=
      quadraticTimeTapeDot t w quadraticW0R12HPLeft quadraticW0R12HQFullRight := by
  let m:=i38JetMk K 31
  let n:=i38JetMk K 30
  let A : K[X]:=quadraticTapeRead X (C z) quadraticW0R12HQDotCheckedTape
  let B : K[X]:=quadraticTimeTapeDot X (C z) quadraticW0R12HQLeft quadraticW0R12HQFullRight
  have nil : (n X)^31=0 := i38_jet_mk_nil (K:=K) 30
  have e : n A=n B := by
    change n (quadraticTapeRead X (C z) quadraticW0R12HQDotCheckedTape)=
      n (quadraticTimeTapeDot X (C z) quadraticW0R12HQLeft quadraticW0R12HQFullRight)
    rw [quadratic_tape_map,hq_dot_map]
    exact (quadratic_w0_r12_hq_dot_checked_read (n X) (n (C z)) (hq_map_quartic n z hz) nil).trans
      (quadratic_w0_r12_hq_short_dot (n X) (n (C z)) nil)
  have h31 : (X:K[X])^31∣A-B := (i38_jet_mk_eq_iff (n:=30) A B).mp e
  have h32 : (X:K[X])^32∣(X:K[X])*A-(X:K[X])*B := by
    have hpow : (X:K[X])^32=(X:K[X])*(X:K[X])^31 := pow_succ' (X:K[X]) 31
    rw [hpow,←mul_sub]
    exact mul_dvd_mul_left (X:K[X]) h31
  have e32 : m ((X:K[X])*A)=m ((X:K[X])*B) :=
    (i38_jet_mk_eq_iff (n:=31) _ _).mpr h32
  have hA : m ((X:K[X])*A)=(m X)*quadraticTapeRead (m X) (m (C z)) quadraticW0R12HQDotCheckedTape := by
    rw [map_mul]
    change m X*m (quadraticTapeRead X (C z) quadraticW0R12HQDotCheckedTape)=_
    rw [quadratic_tape_map]
  have hB : m ((X:K[X])*B)=(m X)*quadraticTimeTapeDot (m X) (m (C z))
      quadraticW0R12HQLeft quadraticW0R12HQFullRight := by
    rw [map_mul]
    change m X*m (quadraticTimeTapeDot X (C z) quadraticW0R12HQLeft quadraticW0R12HQFullRight)=_
    rw [hq_dot_map]
  exact (hA.symm.trans (e32.trans hB)).trans (quadratic_w0_r12_hq_unstrip_dot (m X) (m (C z))).symm

private theorem hq_scale_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (d : R) (p : Segre.Col R) :
    mapColumn f (scale d p)=scale (f d) (mapColumn f p) := by
  simp only [mapColumn,scale,map_mul]

private theorem hq_column_two_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticW0R0Column2 t z=scale (2*d^6) (normalized t u v 2) := by
  let m:=i38JetMk K 31
  let n:=i38JetMk K 32
  let f:=quadraticW0Time32From33 K
  let z : K[X]:=C (a+b)
  let u : K[X]:=C (1+a)
  let v : K[X]:=quadraticJetCentre b (quadraticLiteralJet a b)
  let d : K[X]:=C (quadraticW0Den:K)
  have shorten (p : K[X]) : f (n p)=m p := quadratic_w0_time32_from33_mk p
  have h33 : quadraticW0R0Column2 (n X) (n z)=scale (2*(n d)^6) (normalized (n X) (n u) (n v) 2) :=
    (actual_quadratic_W0_r0_tape_columns a b ha hb).2.1
  have hread : mapColumn f (quadraticW0R0Column2 (n X) (n z))=quadraticW0R0Column2 (m X) (m z) := by
    simp only [mapColumn,quadraticW0R0Column2,quadratic_tape_map,shorten]
  have hscale : f (2*(n d)^6)=2*(m d)^6 := by
    rw [map_mul,map_pow,map_ofNat,shorten d]
  have hnorm : mapColumn f (normalized (n X) (n u) (n v) 2)=normalized (m X) (m u) (m v) 2 := by
    rw [normalized_map,shorten X,shorten u,shorten v]
  have e : mapColumn f (quadraticW0R0Column2 (n X) (n z))=
      mapColumn f (scale (2*(n d)^6) (normalized (n X) (n u) (n v) 2)) :=
    congrArg (mapColumn f) h33
  rw [hread,hq_scale_map,hscale,hnorm] at e
  exact e

private theorem hq_column_two_components {R : Type*} [CommRing R] (t z s : R) (p : Segre.Col R)
    (h : quadraticW0R0Column2 t z=scale s p) :
    quadraticTapeRead t z quadraticW0C2StrictRemainder=s*p.a ∧
    quadraticTapeRead t z quadraticW0C2MassRemainder=s*p.b ∧
    quadraticTapeRead t z quadraticW0C2ClockRemainder=s*p.c := by
  have ha:=congrArg (fun q : Segre.Col R=>q.a) h
  have hb:=congrArg (fun q : Segre.Col R=>q.b) h
  have hc:=congrArg (fun q : Segre.Col R=>q.c) h
  change quadraticTapeRead t z quadraticW0C2StrictRemainder=s*p.a at ha
  change quadraticTapeRead t z quadraticW0C2MassRemainder=s*p.b at hb
  change quadraticTapeRead t z quadraticW0C2ClockRemainder=s*p.c at hc
  exact ⟨ha,hb,hc⟩

private theorem hq_dot_scale {R : Type*} [CommRing R] (d : R) (U Q V : Segre.Col R) :
    ((4*d^7)*(U.b*V.c-U.c*V.b))*((2*d^6)*Q.a)+
    ((4*d^7)*(U.c*V.a-U.a*V.c))*((2*d^6)*Q.b)+
    ((4*d^7)*(U.a*V.b-U.b*V.a))*((2*d^6)*Q.c)=
      -((8*d^13)*Segre.det U Q V) := by
  simp only [Segre.det]
  ring

theorem actual_quadratic_W0_hq_dot_arms_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticTimeTapeDot t z quadraticW0R12HPLeft quadraticW0R12HQFullRight=
      -((8*d^13)*Segre.det (normalized t u v 0) (normalized t u v 2) (normalized t u v 3)) := by
  let m:=i38JetMk K 31
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
  let d:=m (C (quadraticW0Den:K))
  have ah : quadraticTapeRead t z quadraticW0R12HACheckedTape=
      (4*d^7)*((normalized t u v 0).b*(normalized t u v 3).c-
               (normalized t u v 0).c*(normalized t u v 3).b) :=
    actual_quadratic_W0_h_a_read_32 a b ha hb
  have bh : quadraticTapeRead t z quadraticW0R12HBCheckedTape=
      (4*d^7)*((normalized t u v 0).c*(normalized t u v 3).a-
               (normalized t u v 0).a*(normalized t u v 3).c) :=
    actual_quadratic_W0_h_b_read_32 a b ha hb
  have ch : quadraticTapeRead t z quadraticW0R12HCCheckedTape=
      (4*d^7)*((normalized t u v 0).a*(normalized t u v 3).b-
               (normalized t u v 0).b*(normalized t u v 3).a) :=
    actual_quadratic_W0_h_c_read_32 a b ha hb
  have q : quadraticW0R0Column2 t z=scale (2*d^6) (normalized t u v 2) :=
    hq_column_two_32 a b ha hb
  obtain ⟨qa,qb,qc⟩:=hq_column_two_components t z (2*d^6) (normalized t u v 2) q
  change quadraticTapeRead t z quadraticW0R12HACheckedTape*quadraticTapeRead t z quadraticW0C2StrictRemainder+
      quadraticTapeRead t z quadraticW0R12HBCheckedTape*quadraticTapeRead t z quadraticW0C2MassRemainder+
      quadraticTapeRead t z quadraticW0R12HCCheckedTape*quadraticTapeRead t z quadraticW0C2ClockRemainder=
    -((8*d^13)*Segre.det (normalized t u v 0) (normalized t u v 2) (normalized t u v 3))
  rw [ah,bh,ch,qa,qb,qc]
  exact hq_dot_scale d (normalized t u v 0) (normalized t u v 2) (normalized t u v 3)

theorem actual_quadratic_W0_hq_dot_read_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    t*quadraticTapeRead t z quadraticW0R12HQDotCheckedTape=
      -((8*d^13)*Segre.det (normalized t u v 0) (normalized t u v 2) (normalized t u v 3)) := by
  have h:=biquad_modulus_vanishes a b ha hb
  have hz : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    linear_combination h
  exact (quadratic_w0_r12_hq_dot_restore (a+b) hz).trans
    (actual_quadratic_W0_hq_dot_arms_32 a b ha hb)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
