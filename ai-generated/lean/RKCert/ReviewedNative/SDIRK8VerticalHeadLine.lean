module

public import RKCert.ReviewedNative.SDIRK8DimensionfulLostWindow
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! At either special shift the physical accelerator is a scalar
combination of the seed, first hop, and true quadratic defect. Its
first-order relation is a direct consequence of the unnormalized
defect line, not an interpolation or a rank hypothesis. -/
namespace RKResearch.Certified.Graded.DelayedRatio
variable {I K : Type*} [Field K]

private theorem head_one (M : (I→K)→ₗ[K](I→K)) (h z : I→K) (g : K) (seed : M z=h*z) :
    rawHead M h z g g=g^3 • (g^2 • z+g • M z-rawDefect M h z g) := by
  funext i
  simp only [rawHead,rawSlope,rawFeed,rawBeta,rawDefect,seed,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
    Pi.smul_apply,Pi.one_apply,smul_eq_mul]
  ring

private theorem head_two (M : (I→K)→ₗ[K](I→K)) (h z : I→K) (g : K) (seed : M z=h*z) :
    rawHead M h z g (2*g)=(4*g^3) • (g^2 • z-rawDefect M h z g) := by
  funext i
  simp only [rawHead,rawSlope,rawFeed,rawBeta,rawDefect,seed,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
    Pi.smul_apply,Pi.one_apply,smul_eq_mul]
  ring

theorem vertical_one (M : (I→K)→ₗ[K](I→K)) (h z : I→K) (g : K) (seed : M z=h*z)
    (line : g^2 • (h*rawDefect M h z g)=rawBeta g g • M (rawDefect M h z g)) (i : I) :
    (h i-g)*rawHead M h z g g i=2*M (rawHead M h z g g) i := by
  let d:=rawDefect M h z g
  have defn : d i=g^2*z i+2*g*M z i+2*M (M z) i-h i*M z i := by
    simp only [d,rawDefect,←seed,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  have l : g^2*(h i*d i)=(g^2+2*g*g-g^2)*M d i:=congrFun line i
  have s : M z i=h i*z i:=congrFun seed i
  rw [head_one M h z g seed,map_smul,map_sub,map_add,map_smul,map_smul]
  change (h i-g)*(g^3*(g^2*z i+g*M z i-d i))=2*(g^3*(g^2*M z i+g*M (M z) i-M d i))
  linear_combination -g*l+g^4*defn-g^5*s

theorem vertical_two (M : (I→K)→ₗ[K](I→K)) (h z : I→K) (g : K) (seed : M z=h*z)
    (line : g^2 • (h*rawDefect M h z g)=rawBeta g (2*g) • M (rawDefect M h z g)) (i : I) :
    h i*rawHead M h z g (2*g) i=M (rawHead M h z g (2*g)) i := by
  let d:=rawDefect M h z g
  have l : g^2*(h i*d i)=(g^2+2*g*(2*g)-(2*g)^2)*M d i:=congrFun line i
  have s : M z i=h i*z i:=congrFun seed i
  rw [head_two M h z g seed,map_smul,map_sub,map_smul]
  change h i*(4*g^3*(g^2*z i-d i))=4*g^3*(g^2*M z i-M d i)
  linear_combination -(4*g)*l-(4*g^5)*s

end RKResearch.Certified.Graded.DelayedRatio
