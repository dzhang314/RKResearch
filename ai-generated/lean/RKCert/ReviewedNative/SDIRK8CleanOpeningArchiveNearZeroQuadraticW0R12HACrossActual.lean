module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HACrossChecked
public import RKCert.ReviewedNative.ValuationMonicTimeJetModel
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticFaceUnit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Physical specialization of the first H coordinate at W=0.
The rear has a checked 33-slot read, pushed to 32 by quotient
factorization. The front is already arbitrary-ring. No fit for
either residual or any additional cross coordinate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open ArchiveQ0.ExteriorPencil.ConstantColumns (normalized_map mapColumn)
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil)

noncomputable def quadraticW0Time32From33 (K : Type*) [CommRing K] :
    I38JetQuotient K 32→+*I38JetQuotient K 31 :=
  Ideal.Quotient.factor
    (show Ideal.span {((X:K[X])^33)} ≤ Ideal.span {((X:K[X])^32)} from
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (X:K[X]) (Nat.le_succ 32)))

theorem quadratic_w0_time32_from33_mk {K : Type*} [CommRing K] (p : K[X]) :
    quadraticW0Time32From33 K (i38JetMk K 32 p)=i38JetMk K 31 p := rfl

theorem actual_quadratic_W0_rear_polar_read_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead t z quadraticW0C3MassRemainder=(2*d^6)*(normalized t u v 3).b ∧
    quadraticTapeRead t z quadraticW0C3ClockRemainder=(2*d^6)*(normalized t u v 3).c := by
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
  have mb : f (normalized (n X) (n u) (n v) 3).b=(normalized (m X) (m u) (m v) 3).b :=
    congrArg (fun p : Segre.Col (I38JetQuotient K 31)=>p.b) mapped
  have mc : f (normalized (n X) (n u) (n v) 3).c=(normalized (m X) (m u) (m v) 3).c :=
    congrArg (fun p : Segre.Col (I38JetQuotient K 31)=>p.c) mapped
  have hb33 : quadraticTapeRead (n X) (n z) quadraticW0C3MassRemainder=
      (2*(n d)^6)*(normalized (n X) (n u) (n v) 3).b :=
    actual_quadratic_W0_mass_c3_b_checked a b ha hb
  have hc33 : quadraticTapeRead (n X) (n z) quadraticW0C3ClockRemainder=
      (2*(n d)^6)*(normalized (n X) (n u) (n v) 3).c :=
    actual_quadratic_W0_clock_c3_c_checked a b ha hb
  change quadraticTapeRead (m X) (m z) quadraticW0C3MassRemainder=
      (2*(m d)^6)*(normalized (m X) (m u) (m v) 3).b ∧
    quadraticTapeRead (m X) (m z) quadraticW0C3ClockRemainder=
      (2*(m d)^6)*(normalized (m X) (m u) (m v) 3).c
  constructor
  · have e:=congrArg f hb33
    simpa only [quadratic_tape_map,map_mul,map_pow,map_ofNat,shorten,mb] using e
  · have e:=congrArg f hc33
    simpa only [quadratic_tape_map,map_mul,map_pow,map_ofNat,shorten,mc] using e

private theorem h_a_scale {R : Type*} [CommRing R] (d a b c e : R) :
    ((2*d)*a)*((2*d^6)*e)-((2*d)*b)*((2*d^6)*c)=(4*d^7)*(a*e-b*c) := by
  ring

theorem actual_quadratic_W0_h_a_read_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead t z quadraticW0R12HACheckedTape=
      (4*d^7)*((normalized t u v 0).b*(normalized t u v 3).c-
               (normalized t u v 0).c*(normalized t u v 3).b) := by
  let m:=i38JetMk K 31
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
  let d:=m (C (quadraticW0Den:K))
  change quadraticTapeRead t z quadraticW0R12HACheckedTape=
    (4*d^7)*((normalized t u v 0).b*(normalized t u v 3).c-
             (normalized t u v 0).c*(normalized t u v 3).b)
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
  have ub : quadraticTapeRead t z quadraticW0C0MassTape=(2*d)*(normalized t u v 0).b :=
    actual_quadratic_W0_mass_c0_b_checked m a b ha hb
  have uc : quadraticTapeRead t z quadraticW0C0ClockTape=(2*d)*(normalized t u v 0).c :=
    actual_quadratic_W0_clock_c0_c_checked m a b ha hb
  obtain ⟨rb,rc⟩ := actual_quadratic_W0_rear_polar_read_32 a b ha hb
  change quadraticTapeRead t z quadraticW0C3MassRemainder=(2*d^6)*(normalized t u v 3).b at rb
  change quadraticTapeRead t z quadraticW0C3ClockRemainder=(2*d^6)*(normalized t u v 3).c at rc
  rw [quadratic_w0_r12_h_a_read t z rel nil,ub,uc,rb,rc]
  exact h_a_scale d (normalized t u v 0).b (normalized t u v 0).c
    (normalized t u v 3).b (normalized t u v 3).c

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
