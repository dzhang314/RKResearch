module
public import SDIRKSevenAAPowerJetResultant
public import SDIRKSevenAAHensel3Actual
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

noncomputable section

def rationalShiftPower (a : ℚ) (m : Nat) : ℚ[X] := (X-C a)^m

theorem rationalShiftPower_coprime {a b : ℚ} (m n : Nat) (h : a≠b) :
    IsCoprime (rationalShiftPower a m) (rationalShiftPower b n) :=
  (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow

/-- Combine the four factors over Q, where differences of the distinct
shifts are units. Transfer the monic product back to Z afterwards. -/
theorem aa_joint_strip_dvd_of_individual
    (r0 : (X:ℤ[X])^40∣aaJointResultant)
    (r1 : ((X:ℤ[X])-1)^6∣aaJointResultant)
    (r3 : ((X:ℤ[X])-3)^10∣aaJointResultant)
    (r4 : ((X:ℤ[X])-4)^5∣aaJointResultant) : aaJointStrip∣aaJointResultant := by
  let ψ := Int.castRingHom ℚ
  let R := aaJointResultant.map ψ
  have c0 : rationalShiftPower 0 40 ∣ R := by
    simpa [R,rationalShiftPower,Polynomial.C_ofNat] using Polynomial.map_dvd ψ r0
  have c1 : rationalShiftPower 1 6 ∣ R := by
    simpa [R,rationalShiftPower,Polynomial.C_ofNat] using Polynomial.map_dvd ψ r1
  have c3 : rationalShiftPower 3 10 ∣ R := by
    simpa [R,rationalShiftPower,Polynomial.C_ofNat] using Polynomial.map_dvd ψ r3
  have c4 : rationalShiftPower 4 5 ∣ R := by
    simpa [R,rationalShiftPower,Polynomial.C_ofNat] using Polynomial.map_dvd ψ r4
  have i01 := rationalShiftPower_coprime 40 6 (by norm_num : (0:ℚ)≠1)
  have i03 := rationalShiftPower_coprime 40 10 (by norm_num : (0:ℚ)≠3)
  have i04 := rationalShiftPower_coprime 40 5 (by norm_num : (0:ℚ)≠4)
  have i13 := rationalShiftPower_coprime 6 10 (by norm_num : (1:ℚ)≠3)
  have i14 := rationalShiftPower_coprime 6 5 (by norm_num : (1:ℚ)≠4)
  have i34 := rationalShiftPower_coprime 10 5 (by norm_num : (3:ℚ)≠4)
  have mul := ((i04.mul_left i14).mul_left i34).mul_dvd ((i03.mul_left i13).mul_dvd (i01.mul_dvd c0 c1) c3) c4
  apply (Polynomial.map_dvd_map ψ Int.cast_injective aaJointStrip_monic).mp
  simpa [R,aaJointStrip,rationalShiftPower,Polynomial.C_ofNat] using mul

theorem aa_joint_strip_dvd_of_jet_replays
    (r0 : hensel0Passed=true) (r1 : hensel1Passed=true)
    (r3 : hensel3Passed=true) (r4 : hensel4Passed=true) : aaJointStrip∣aaJointResultant :=
  aa_joint_strip_dvd_of_individual (aa_sum_zero_pow_dvd_of_replay r0) (aa_sum_one_pow_dvd_of_replay r1)
    (aa_sum_three_pow_dvd_of_replay r3) (aa_sum_four_pow_dvd_of_replay r4)

variable {K : Type*} [Field K] [CharZero K]

/-- All fixed exceptional factors are now paid, separately from the
original structural spectral projection and the remaining generic fibers. -/
theorem aa_actual_joint_quotient_of_jet_replays (primary : primaryCoeffPassed=true)
    (leader : leaderAllPassed=true)
    (r0 : hensel0Passed=true) (r1 : hensel1Passed=true)
    (r3 : hensel3Passed=true) (r4 : hensel4Passed=true)
    {z u v : K} (point : AAAlgebraicPoint z u v) (hs : AAGenericSpectralRead z u v) :
    aaJointQuotient.eval₂ (Int.castRingHom K) (u+v)=0 :=
  aa_actual_joint_quotient_of_spectral_read primary leader (aa_joint_strip_dvd_of_jet_replays r0 r1 r3 r4) point hs

/-- The genuine `HasOrder` wrapper; no integral arithmetic receipt
replaces any guard at the actual field point. -/
theorem actual_guarded_AA_joint_quotient_of_replays
    (primary : primaryCoeffPassed=true) (four : fourPassed=true)
    (dReceipt : secondaryCoeffPassed=true) (hReceipt : secondaryHPassed=true)
    (leader : leaderAllPassed=true)
    (r0 : hensel0Passed=true) (r1 : hensel1Passed=true)
    (r3 : hensel3Passed=true) (r4 : hensel4Passed=true)
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) :
    aaJointQuotient.eval₂ (Int.castRingHom K) (frontFirstGap γ A+rearFirstGap γ A)=0 := by
  obtain ⟨point,_⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2
  exact aa_actual_joint_quotient_of_jet_replays primary leader r0 r1 r3 r4 point
    ⟨actual_AA_primary_horizon_of_literal_coefficients primary point,
    actual_scalar_AA_four_sums_of_literal_replay four point,
    aa_actual_H_or_leader_zero_of_literal_receipts dReceipt hReceipt point,
    actual_AA_secondaryD_zero_of_literal_coefficients dReceipt point⟩

#print axioms aa_joint_strip_dvd_of_individual
#print axioms aa_joint_strip_dvd_of_jet_replays
#print axioms actual_guarded_AA_joint_quotient_of_replays

end
end RKResearch.Certified.MixedResidue.AAFour
end
