module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HACrossActual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossActual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossActual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0SampleRead
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact physical sign and scale of H dot P, without any
computed dot tape. The peeled r2 identity names its signed
right-guard term; there is no numerical remainder fit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (rearGuard)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (i38JetMk)

private theorem hp_dot_scale {R : Type*} [CommRing R] (d : R) (U V P : Segre.Col R) :
    ((4*d^7)*(U.b*V.c-U.c*V.b))*((2*d)*P.a)+
    ((4*d^7)*(U.c*V.a-U.a*V.c))*((2*d)*P.b)+
    ((4*d^7)*(U.a*V.b-U.b*V.a))*((2*d)*P.c)=
      (8*d^8)*Segre.det P U V := by
  simp only [Segre.det]
  ring

theorem actual_quadratic_W0_hp_dot_arms_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticTimeTapeDot t z quadraticW0R12HPLeft quadraticW0R12HPRight=
      (8*d^8)*Segre.det (normalized t u v 1) (normalized t u v 0) (normalized t u v 3) := by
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
  have ap : quadraticTapeRead t z quadraticW0C1StrictTape=(2*d)*(normalized t u v 1).a :=
    actual_quadratic_W0_strict_c1_a_checked m a b ha hb
  have bp : quadraticTapeRead t z quadraticW0C1MassTape=(2*d)*(normalized t u v 1).b :=
    actual_quadratic_W0_mass_c1_b_checked m a b ha hb
  have cp : quadraticTapeRead t z quadraticW0C1ClockTape=(2*d)*(normalized t u v 1).c :=
    actual_quadratic_W0_clock_c1_c_checked m a b ha hb
  change quadraticTapeRead t z quadraticW0R12HACheckedTape*quadraticTapeRead t z quadraticW0C1StrictTape+
      quadraticTapeRead t z quadraticW0R12HBCheckedTape*quadraticTapeRead t z quadraticW0C1MassTape+
      quadraticTapeRead t z quadraticW0R12HCCheckedTape*quadraticTapeRead t z quadraticW0C1ClockTape=
    (8*d^8)*Segre.det (normalized t u v 1) (normalized t u v 0) (normalized t u v 3)
  rw [ah,bh,ch,ap,bp,cp]
  exact hp_dot_scale d (normalized t u v 0) (normalized t u v 3) (normalized t u v 1)

def quadraticW0R12PeeledR2 {R : Type*} [CommRing R] (g u v : R) : R :=
  (3-v)*Segre.det (normalized g u v 1) (normalized g u v 2) (normalized g u v 3)-
    rearGuard v*Segre.det (normalized g u v 1) (normalized g u v 0) (normalized g u v 3)

private theorem hp_swap {R : Type*} [CommRing R] (x y z : Segre.Col R) :
    Segre.det x y z= -Segre.det y x z := by
  simp only [Segre.det]
  ring

private theorem hp_peel_arith {R : Type*} [CommRing R] (g v guard A B : R) :
    g*guard*(-B)+(g*(3-v))*A=g*((3-v)*A-guard*B) := by
  ring

theorem quadratic_w0_r12_r2_peel {R : Type*} [CommRing R] (g u v : R) :
    quadraticNormalizedResidual g u v 2=g*quadraticW0R12PeeledR2 g u v := by
  change g*rearGuard v*Segre.det (normalized g u v 0) (normalized g u v 1) (normalized g u v 3)+
      (g*(3-v))*Segre.det (normalized g u v 1) (normalized g u v 2) (normalized g u v 3)=
    g*quadraticW0R12PeeledR2 g u v
  rw [hp_swap (normalized g u v 0) (normalized g u v 1) (normalized g u v 3)]
  exact hp_peel_arith g v (rearGuard v)
    (Segre.det (normalized g u v 1) (normalized g u v 2) (normalized g u v 3))
    (Segre.det (normalized g u v 1) (normalized g u v 0) (normalized g u v 3))

private theorem hp_scaled_arith {R : Type*} [CommRing R] (d v guard A B : R) :
    (8*d^14)*((3-v)*A-guard*B)=(3*d-d*v)*((8*d^13)*A)-(d^6*guard)*((8*d^8)*B) := by
  ring

theorem quadratic_w0_r12_r2_scaled_dot {R : Type*} [CommRing R] (g u v d p1 Γ D HP : R)
    (hv : p1=d*v) (hΓ : Γ=d^6*rearGuard v)
    (hD : D=(8*d^13)*Segre.det (normalized g u v 1) (normalized g u v 2) (normalized g u v 3))
    (hHP : HP=(8*d^8)*Segre.det (normalized g u v 1) (normalized g u v 0) (normalized g u v 3)) :
    (8*d^14)*quadraticW0R12PeeledR2 g u v=(3*d-p1)*D-Γ*HP := by
  rw [hv,hΓ,hD,hHP]
  exact hp_scaled_arith d v (rearGuard v)
    (Segre.det (normalized g u v 1) (normalized g u v 2) (normalized g u v 3))
    (Segre.det (normalized g u v 1) (normalized g u v 0) (normalized g u v 3))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
