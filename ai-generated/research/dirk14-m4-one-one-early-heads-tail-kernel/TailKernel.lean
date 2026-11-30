module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4TailKernel

open Lean.Grind

variable {K : Type} [CommRing K]

theorem consecutiveDenominators (s t d y : K)
    (hstep : t-s=1) (oldRead : s*d=y) (newRead : t*d=y) :
    d=0 ∧ y=0 := by
  have hh := congrArg (fun z : K => z*d) hstep
  constructor <;> grind only

theorem anchoredCubicCoefficients (a b c r : K)
    (ha : a=2*r*a) (hb : b=3*r*b) (hc : c=4*r*c) :
    a*b=0 ∧ b*c=0 ∧ 2*(a*c)=0 := by
  have hab := congrArg (fun z : K => b*z) ha
  have hba := congrArg (fun z : K => a*z) hb
  have hbc := congrArg (fun z : K => c*z) hb
  have hcb := congrArg (fun z : K => b*z) hc
  have hac := congrArg (fun z : K => c*z) ha
  have hca := congrArg (fun z : K => a*z) hc
  have htwo := congrArg (fun z : K => 2*z) hac
  have hab' : a*b=0 := by grind only
  have hbc' : b*c=0 := by grind only
  refine ⟨hab',hbc',?_⟩
  grind only

variable {F : Type} [Field F]

theorem zeroDiagonalExtends (y z : F) (hy : y ≠ 0) (readZero : y*z=0) : z=0 := by
  have hunit : y*y⁻¹=1 := Field.mul_inv_cancel hy
  calc
    z = (y*z)*y⁻¹ := by
      have hr := congrArg (fun v : F => v*z) hunit
      grind only
    _ = 0 := by rw [readZero]; grind only

theorem maximumPrimitiveBudget (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 3) :
    j ≤ 3 ∧ j+1 ≤ 4 ∧ j+2 ≤ 5 := by omega

end RKResearch.DIRK14.M4TailKernel

#print axioms RKResearch.DIRK14.M4TailKernel.consecutiveDenominators
#print axioms RKResearch.DIRK14.M4TailKernel.anchoredCubicCoefficients
#print axioms RKResearch.DIRK14.M4TailKernel.zeroDiagonalExtends
