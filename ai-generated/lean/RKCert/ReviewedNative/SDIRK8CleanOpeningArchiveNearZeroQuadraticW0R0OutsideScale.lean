module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0ConditionalFit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two future exact checks are independent. One concerns
the bare determinant remainder in the time quotient. The other
is only a four-list scalar equality, with S outside Packing. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open VerticalHistorical (i38JetMk)
open IntegerPolyRootReplay (eval_scale)

def QuadraticW0R0LinearFit (p : QuadraticTimeTapes) : Prop :=
  ∀ k : Fin 4,
    p k=IntegerPolyRootReplay.scale (quadraticW0R0OuterScale:ℤ) (quadraticW0R0ShiftedSmallTape k)

section
variable {R : Type*} [CommRing R]

theorem quadratic_w0_r0_linear_tape_read (t z : R) (p : QuadraticTimeTapes)
    (fit : QuadraticW0R0LinearFit p) :
    quadraticTapeRead t z p=
      ((quadraticW0R0OuterScale:ℤ):R)*quadraticTapeRead t z quadraticW0R0ShiftedSmallTape := by
  have h (k : Fin 4) := fit k
  simp only [quadraticTapeRead,h,eval_scale]
  ring
end

variable {K R : Type*} [Field K] [CharZero K] [CommRing R]

theorem quadratic_w0_r0_target_of_linear_fit (m : K[X]→+*R)
    (a b : K) (ha : a^2=2) (hb : b^2=3) (p : QuadraticTimeTapes)
    (fit : QuadraticW0R0LinearFit p) :
    let d:=m (C (quadraticW0Den:K))
    let q:=quadraticW0StrippedPolynomial a b ha hb 0
    quadraticTapeRead (m X) (m (C (a+b))) p=(8*d^13)*((m X)^3*m q) := by
  let f:=m.comp (C:K→+*K[X])
  have hc : ((quadraticW0R0OuterScale:ℤ):R)=m (C (quadraticW0R0OuterScale:K)) := by
    simp only [Int.cast_natCast]
    change (quadraticW0R0OuterScale:R)=f (quadraticW0R0OuterScale:K)
    exact (map_natCast f _).symm
  change quadraticTapeRead (m X) (m (C (a+b))) p=
    (8*(m (C (quadraticW0Den:K)))^13)*((m X)^3*m (quadraticW0StrippedPolynomial a b ha hb 0))
  rw [quadratic_w0_r0_linear_tape_read _ _ p fit,hc]
  exact quadratic_w0_r0_scaled_target_read m a b ha hb

theorem actual_quadratic_W0_r0_fit_of_two_tape_checks (a b : K) (ha : a^2=2) (hb : b^2=3)
    (p : QuadraticTimeTapes)
    (detRead : let m:=i38JetMk K 32
      quadraticW0R0TapeDet (m X) (m (C (a+b)))=quadraticTapeRead (m X) (m (C (a+b))) p)
    (linear : QuadraticW0R0LinearFit p) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb 0
    (X:K[X])^33∣quadraticNormalizedResidual X u v 0-X^3*q := by
  apply actual_quadratic_W0_r0_fit_of_scaled_target a b ha hb
  exact detRead.trans (quadratic_w0_r0_target_of_linear_fit (i38JetMk K 32) a b ha hb p linear)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
