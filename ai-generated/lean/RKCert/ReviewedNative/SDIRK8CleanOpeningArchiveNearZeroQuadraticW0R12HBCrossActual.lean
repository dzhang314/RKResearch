module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HACrossActual
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticFaceUnit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Physical H.b at the same literal W=0 and 32-slot quotient.
The strict rear is moved from its paid 33-slot read by the existing
quotient factor; the rear polar is already moved. No other H
coordinate, dot product, or residual fit is proved here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open ArchiveQ0.ExteriorPencil.ConstantColumns (normalized_map mapColumn)
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil)

theorem actual_quadratic_W0_rear_strict_read_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead t z quadraticW0C3StrictRemainder=(2*d^6)*(normalized t u v 3).a := by
  let f:=quadraticW0Time32From33 K
  let n:=i38JetMk K 32
  let m:=i38JetMk K 31
  let u : K[X]:=C (1+a)
  let v : K[X]:=quadraticJetCentre b (quadraticLiteralJet a b)
  let z : K[X]:=C (a+b)
  let d : K[X]:=C (quadraticW0Den:K)
  have shorten (p : K[X]) : f (n p)=m p := quadratic_w0_time32_from33_mk p
  have mapped :
      mapColumn f (normalized (n X) (n u) (n v) 3)=normalized (m X) (m u) (m v) 3 := by
    simp only [normalized_map,shorten]
  have ma : f (normalized (n X) (n u) (n v) 3).a=(normalized (m X) (m u) (m v) 3).a :=
    congrArg (fun p : Segre.Col (I38JetQuotient K 31)=>p.a) mapped
  have h33 : quadraticTapeRead (n X) (n z) quadraticW0C3StrictRemainder=
      (2*(n d)^6)*(normalized (n X) (n u) (n v) 3).a :=
    actual_quadratic_W0_strict_c3_a_checked a b ha hb
  change quadraticTapeRead (m X) (m z) quadraticW0C3StrictRemainder=
    (2*(m d)^6)*(normalized (m X) (m u) (m v) 3).a
  have e:=congrArg f h33
  simpa only [quadratic_tape_map,map_mul,map_pow,map_ofNat,shorten,ma] using e

private theorem h_b_scale {R : Type*} [CommRing R] (d pc pa ra rc : R) :
    ((2*d)*pc)*((2*d^6)*ra)-((2*d)*pa)*((2*d^6)*rc)=
      (4*d^7)*(pc*ra-pa*rc) := by
  ring

theorem actual_quadratic_W0_h_b_read_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead t z quadraticW0R12HBCheckedTape=
      (4*d^7)*((normalized t u v 0).c*(normalized t u v 3).a-
               (normalized t u v 0).a*(normalized t u v 3).c) := by
  let m:=i38JetMk K 31
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
  let d:=m (C (quadraticW0Den:K))
  change quadraticTapeRead t z quadraticW0R12HBCheckedTape=
    (4*d^7)*((normalized t u v 0).c*(normalized t u v 3).a-
             (normalized t u v 0).a*(normalized t u v 3).c)
  have h:=biquad_modulus_vanishes a b ha hb
  have quartic : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    linear_combination h
  let f:=m.comp (C:K→+*K[X])
  have rel : z^4=10*z^2-1 := by
    have e:=congrArg f quartic
    simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,f,RingHom.comp_apply,z] using e
  have nil : t^32=0 := i38_jet_mk_nil (K:=K) 31
  have uc : quadraticTapeRead t z quadraticW0C0ClockTape=(2*d)*(normalized t u v 0).c :=
    actual_quadratic_W0_clock_c0_c_checked m a b ha hb
  have ua : quadraticTapeRead t z quadraticW0C0StrictTape=(2*d)*(normalized t u v 0).a :=
    actual_quadratic_W0_strict_c0_a_checked m a b ha hb
  have ra : quadraticTapeRead t z quadraticW0C3StrictRemainder=(2*d^6)*(normalized t u v 3).a :=
    actual_quadratic_W0_rear_strict_read_32 a b ha hb
  obtain ⟨_,rc⟩ := actual_quadratic_W0_rear_polar_read_32 a b ha hb
  change quadraticTapeRead t z quadraticW0C3ClockRemainder=(2*d^6)*(normalized t u v 3).c at rc
  rw [quadratic_w0_r12_h_b_read t z rel nil,uc,ua,ra,rc]
  exact h_b_scale d (normalized t u v 0).c (normalized t u v 0).a
    (normalized t u v 3).a (normalized t u v 3).c

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
