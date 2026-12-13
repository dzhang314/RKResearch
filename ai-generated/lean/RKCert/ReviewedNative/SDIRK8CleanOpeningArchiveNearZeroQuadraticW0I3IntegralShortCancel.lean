module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortIntegralLedger
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The final integer scale is a named constant unit in the
original polynomial field. The conditional endpoint consumes
only a genuine 16-slot fit for the integral short model. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

def quadraticW0I3IntegralDen (K : Type*) [Field K] : K :=
  let d : K:=quadraticW0Den
  let l : K:=quadraticW0R0SmallDen
  let s:=l*d^6
  (2:K)^7*l^9*s^6*d^20

noncomputable def quadraticW0I3IntegralModel (a b : K) (ha : a^2=2) (hb : b^2=3) : K[X] :=
  let d : K:=quadraticW0Den
  let l : K:=quadraticW0R0SmallDen
  let s:=l*d^6
  quadraticI3IntegralShortModel (C (1+a)) (quadraticJetCentre b (quadraticLiteralJet a b))
    (C d) (C l) (C s) (quadraticW0StrippedPolynomial a b ha hb)

theorem quadratic_W0_I3_integral_den_unit :
    IsUnit (C (quadraticW0I3IntegralDen K)) := by
  have hd : (quadraticW0Den:K)≠0 := Nat.cast_ne_zero.mpr (by simp [quadraticW0Den])
  have hl : (quadraticW0R0SmallDen:K)≠0 := Nat.cast_ne_zero.mpr (by simp [quadraticW0R0SmallDen])
  have hs : (quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6≠0 := mul_ne_zero hl (pow_ne_zero _ hd)
  have h2 : (2:K)≠0 := by norm_num
  apply isUnit_C.mpr
  apply isUnit_iff_ne_zero.mpr
  unfold quadraticW0I3IntegralDen
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hl))
    (pow_ne_zero _ hs)) (pow_ne_zero _ hd)

theorem actual_quadratic_W0_I3_integral_model_ledger (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    quadraticW0I3IntegralModel a b ha hb=C (quadraticW0I3IntegralDen K)*quadraticI3ShortPolynomial u v q := by
  let d : K:=quadraticW0Den
  let l : K:=quadraticW0R0SmallDen
  let s:=l*d^6
  let u : K[X]:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  have middle:=actual_quadratic_W0_short_input_zeros a b ha hb
  have scalar : ((2:K[X])^7*(C l)^9*(C s)^6*(C d)^20)=C (quadraticW0I3IntegralDen K) := by
    change _=(C:K→+*K[X]) ((2:K)^7*l^9*s^6*d^20)
    simp only [map_mul,map_pow,map_ofNat]
  change quadraticI3IntegralShortModel u v (C d) (C l) (C s) q=
    C (quadraticW0I3IntegralDen K)*quadraticI3ShortPolynomial u v q
  rw [quadratic_I3_integral_short_ledger u v (C d) (C l) (C s) q middle.1 middle.2,scalar]

theorem actual_quadratic_I3_W0_of_integral_short_fit (a b : K) (ha : a^2=2) (hb : b^2=3)
    (fit : (X:K[X])^16∣quadraticW0I3IntegralModel a b ha hb) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  have eq:=actual_quadratic_W0_I3_integral_model_ledger a b ha hb
  have paid := quadratic_W0_I3_integral_den_unit (K:=K)
  rw [eq] at fit
  exact actual_quadratic_I3_W0_of_short_incidence a b ha hb ((paid.dvd_mul_left).mp fit)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
