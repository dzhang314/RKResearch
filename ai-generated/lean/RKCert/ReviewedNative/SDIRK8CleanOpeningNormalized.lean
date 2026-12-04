module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningOriginalSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Actual normalization of the strict opening equations by the common
(nonzero) diagonal. The ordinary and signed reverse cases use the same
linear-map identity. No assumption about the opening factor is added. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open DelayedRatio
variable {I K : Type*} [Field K]
variable {M : (I→K)→ₗ[K](I→K)} {h z : I→K} {g t : K}

theorem normalized_seed (p : Frame.OpeningLaws M h z g t) :
    (g⁻¹ • M) z=(g⁻¹ • h)*z := by
  rw [LinearMap.smul_apply,p.seed,smul_mul_assoc]

theorem normalized_cube (p : Frame.OpeningLaws M h z g t) :
    let n:=g⁻¹ • M
    let r:=g⁻¹ • h
    (2:K) • n (r*(r*z))=n (n (n z))+r*n (n z) := by
  intro n r
  funext i
  have raw:=congrFun p.cube i
  change 2*M (h*(h*z)) i=M (M (M z)) i+h i*M (M z) i at raw
  dsimp only [n,r]
  simp only [LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,map_smul,smul_smul,
    Pi.smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
  linear_combination (g⁻¹)^3*raw

theorem normalized_defect (ng : g≠0) :
    rawDefect (g⁻¹ • M) (g⁻¹ • h) z 1=(g^2)⁻¹ • rawDefect M h z g := by
  funext i
  simp only [rawDefect,one_pow,one_smul,mul_one,LinearMap.smul_apply,
    smul_mul_assoc,mul_smul_comm,map_smul,smul_smul,Pi.smul_apply,Pi.add_apply,
    Pi.sub_apply,Pi.mul_apply,smul_eq_mul]
  field_simp [ng]

theorem normalized_accelerator (ng : g≠0) :
    rawHead (g⁻¹ • M) (g⁻¹ • h) z 1 (t/g)=(g^5)⁻¹ • rawHead M h z g t := by
  funext i
  simp only [rawHead,rawSlope,rawFeed,rawBeta,one_pow,one_mul,mul_one,LinearMap.smul_apply,
    map_smul,smul_smul,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,smul_eq_mul]
  field_simp [ng]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
