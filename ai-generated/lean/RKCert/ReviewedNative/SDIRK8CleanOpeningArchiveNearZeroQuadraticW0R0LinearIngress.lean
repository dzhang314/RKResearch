module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearSlots
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotChecked
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The bare determinant shape and its conditional original
r0 consequence. No tail multiplication or other residual here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open VerticalHistorical (i38JetMk i38_jet_mk_nil)

theorem quadratic_w0_r0_dot_length (k : Fin 4) :
    (quadraticW0R0DotCheckedTape k).length=33 := by
  fin_cases k <;> rfl

theorem quadratic_w0_r0_dot_prefix (k : Fin 4) (j : Fin 3) :
    (quadraticW0R0DotCheckedTape k).getD j.val 0=0 := by
  fin_cases k <;> fin_cases j <;> rfl

theorem actual_quadratic_W0_r0_fit_from_linear {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (fit : QuadraticW0R0LinearFit quadraticW0R0DotCheckedTape) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb 0
    (X:K[X])^33∣quadraticNormalizedResidual X u v 0-X^3*q := by
  refine actual_quadratic_W0_r0_fit_of_two_tape_checks a b ha hb quadraticW0R0DotCheckedTape ?_ fit
  let m:=i38JetMk K 32
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  have h:=biquad_modulus_vanishes a b ha hb
  have quartic : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    linear_combination h
  let f:=m.comp (C:K→+*K[X])
  have rel : z^4=10*z^2-1 := by
    have e:=congrArg f quartic
    simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,f,RingHom.comp_apply,z] using e
  have nil : t^33=0 := i38_jet_mk_nil (K:=K) 32
  exact quadratic_w0_r0_dot_det_read t z rel nil

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
