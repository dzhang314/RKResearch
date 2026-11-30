module

public import SDIRKSevenAATrivEval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

noncomputable section

def aaSecondaryD {R : Type*} [CommRing R] (z s w : R) : R :=
  @pDSym R (ringArith R) z s w

variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K

def aaLegendreGuard (u v : K) : K :=
  u^3*v^3*arithmeticKappa u*arithmeticKappa v*arithmeticD u*arithmeticD v

private theorem pow_ring (x : K) (n : Nat) : powR x n=x^n := by
  induction n with
  | zero => simp [powR,numR]
  | succ j ih => simp [powR,pow_succ',ih]

private theorem strip_ring (u v : K) : pDGuard u v=aaLegendreGuard u v := by
  norm_num [pDGuard,pKap,pNormalD,aaLegendreGuard,arithmeticKappa,arithmeticD,
    numR,pow_ring,subR]
  ring

/-- The entire integer polynomial relation between the raw doubled
contact and the stripped symmetric D is checked, without a guard
premise at this identity stage. -/
theorem raw_secondary_d_of_literal_coefficients (receipt : secondaryCoeffPassed=true)
    (z u v : K) :
    aaRawProjection z u v=32*aaLegendreGuard u v*aaSecondaryD z (u+v) (u*v) := by
  letI : Arithmetic TrivCoeff := trivArith
  let f := coeffTrivMap z v u
  have h := coeffTriv_zero z v u secondaryDifference receipt
  change f.f (pRaw trivZ trivU trivV ⊖ numR 32*pDGuard trivU trivV*
    pDSym trivZ (trivU+trivV) (trivU*trivV))=0 at h
  rw [f.sub,f.mul,f.mul,f.num,pRaw_map,pDGuard_map] at h
  unfold pDSym at h
  rw [trihorner_map,f.add,f.mul] at h
  rw [show f.f trivZ=z from coeffTriv_Z z v u,
    show f.f trivU=u from coeffTriv_U z v u, show f.f trivV=v from coeffTriv_V z v u] at h
  rw [raw_program_ring,strip_ring] at h
  apply sub_eq_zero.mp
  simpa only [aaSecondaryD,pDSym,subR,sub_eq_add_neg,numR,Int.ofNat_eq_natCast,
    Int.cast_natCast,Nat.cast_ofNat,Int.cast_ofNat] using h

private theorem first_sample (t : K) (den : arithmeticH t 1≠0) :
    aaBankSeed t 1=arithmeticKappa t := by
  unfold aaBankSeed localClock
  apply (div_eq_iff den).mpr
  norm_num
  rw [arithmeticH_firstAdvance,←arithmeticH_one]
  ring

/-- Both stripped first-pair factors and both normalizers are
earned from the six literal nonzero seed reads of the actual chart.
No sign, middle pivot, or leading-coefficient claim is used here. -/
theorem aa_legendre_guard_ne_zero {z u v : K} (point : AAAlgebraicPoint z u v) :
    aaLegendreGuard u v≠0 := by
  have ku := point.seedF 1
  have kv := point.seedR 1
  rw [first_sample u point.normalizerF] at ku
  rw [first_sample v point.normalizerR] at kv
  have du : arithmeticD u≠0 := by
    intro h
    exact point.normalizerF (by rw [arithmeticH_one,h,zero_div])
  have dv : arithmeticD v≠0 := by
    intro h
    exact point.normalizerR (by rw [arithmeticH_one,h,zero_div])
  unfold aaLegendreGuard
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ point.u0) (pow_ne_zero _ point.v0)) ku) kv) du) dv

theorem actual_AA_secondaryD_zero_of_literal_coefficients (receipt : secondaryCoeffPassed=true)
    {z u v : K} (point : AAAlgebraicPoint z u v) : aaSecondaryD z (u+v) (u*v)=0 := by
  have h := raw_secondary_d_of_literal_coefficients receipt z u v
  rw [aaRawProjection_eq,point.D] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (by norm_num) (aa_legendre_guard_ne_zero point))

theorem actual_guarded_AA_secondary_d_of_literal_coefficients {A : Matrix (Fin 8) (Fin 8) K}
    {b : Fin 8→K} {γ : K} (receipt : secondaryCoeffPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) :
    aaSecondaryD γ⁻¹ (frontFirstGap γ A+rearFirstGap γ A)
      (frontFirstGap γ A*rearFirstGap γ A)=0 := by
  obtain ⟨point,_⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr
    f1 f2 r6 r5 u1 u2 v1 v2
  exact actual_AA_secondaryD_zero_of_literal_coefficients receipt point

#print axioms raw_secondary_d_of_literal_coefficients
#print axioms aa_legendre_guard_ne_zero
#print axioms actual_AA_secondaryD_zero_of_literal_coefficients
#print axioms actual_guarded_AA_secondary_d_of_literal_coefficients

end
end RKResearch.Certified.MixedResidue.AAFour
end
