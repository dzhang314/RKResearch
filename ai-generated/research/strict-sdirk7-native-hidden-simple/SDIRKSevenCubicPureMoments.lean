module
public import SDIRKSevenHiddenThirdEntrance
public import RKCert.ReviewedNative.SDIRKSixNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Arbitrary scale of a literal cubic-pure coordinate: actual
integration on the normalized quadratic test span, no hidden-weight
or nonzero-clock assumption. -/
theorem cubic_pure_scaled_quadrature
    (i : Fin 8) (h : CubicPureAt A i) (z q₀ q₁ q₂ : K) :
    let B := SDIRKSix.scaleTable z A
    let x := nodes B
    mat B (fun j=>q₀+q₁*x j+q₂*(x j)^2) i=
      q₀*x i+q₁*(x i)^2/2+q₂*(x i)^3/3 := by
  intro B x
  have g := h (SDIRKSix.seed A) (zeroSpace_mono A (by decide : 2≤3) (SDIRKSix.seed_zero A))
  have a := h (monomialStageDefect A 2) (monomialStageDefect_mem A 2)
  rw [front_defect₃_apply] at a
  have b : SDIRKSix.seed B i=0 := by
    change SDIRKSix.seed (SDIRKSix.scaleTable z A) i=0
    rw [SDIRKSix.seed_scaleTable]
    change z^2*SDIRKSix.seed A i=0
    rw [g,mul_zero]
  have c : mat B x i=(x i)^2/2 := by
    change 2*mat B x i-x i*x i=0 at b
    linear_combination (1/2:K)*b
  have xp : (fun j=>(x j)^2)=z^2 • (fun j=>(nodes A j)^2) := by
    funext j
    change (nodes (SDIRKSix.scaleTable z A) j)^2=z^2*(nodes A j)^2
    rw [SDIRKSix.nodes_scaleTable]
    change (z*nodes A j)^2=z^2*(nodes A j)^2
    ring
  have x3 : mat B (fun j=>(x j)^2) i=(x i)^3/3 := by
    rw [xp,show mat B (z^2 • (fun j=>(nodes A j)^2))=
        z • mat A (z^2 • (fun j=>(nodes A j)^2)) from SDIRKSix.mat_scaleTable z A _]
    have ix : x i=z*nodes A i := by
      change nodes (SDIRKSix.scaleTable z A) i=_
      exact congrFun (SDIRKSix.nodes_scaleTable z A) i
    rw [ix,map_smul]
    change z*(z^2*mat A (fun j=>(nodes A j)^2) i)=(z*nodes A i)^3/3
    linear_combination (z^3/3)*a
  have form : (fun j=>q₀+q₁*x j+q₂*(x j)^2)=
      q₀ • (1:Fin 8→K)+q₁ • x+q₂ • (fun j=>(x j)^2) := by
    funext j
    change q₀+q₁*x j+q₂*(x j)^2=q₀*1+q₁*x j+q₂*(x j)^2
    ring
  rw [form,map_add,map_add,map_smul,map_smul,map_smul]
  change q₀*x i+q₁*mat B x i+q₂*mat B (fun j=>(x j)^2) i=_
  rw [c,x3]
  ring

omit [CharZero K] in
/-- Physical pure cubics annihilate the normalized quadratic seed and
its actual advance, not merely a scalar fit at the clocks. -/
theorem cubic_pure_scaled_seed_advance (ho : HasOrder 7 A b) (hγ : γ≠0)
    (i : Fin 8) (h : CubicPureAt A i) :
    let B := SDIRKSix.scaleTable γ⁻¹ A
    SDIRKSix.seed B i=0 ∧ mat B (SDIRKSix.seed B) i=0 := by
  intro B
  have g := h (SDIRKSix.seed A) (zeroSpace_mono A (by decide : 2≤3) (SDIRKSix.seed_zero A))
  have ng := h (SDIRKSix.tapMap A γ (SDIRKSix.seed A)) (SDIRKSeven.tap_seed_zero ho)
  have sg : SDIRKSix.seed B i=0 := by
    change SDIRKSix.seed (SDIRKSix.scaleTable γ⁻¹ A) i=0
    rw [SDIRKSix.seed_scaleTable]
    change (γ⁻¹)^2*SDIRKSix.seed A i=0
    rw [g,mul_zero]
  have tap : SDIRKSix.tapMap B 1 (SDIRKSix.seed B) i=0 := by
    change SDIRKSix.tapMap (SDIRKSix.scaleTable γ⁻¹ A) 1
      (SDIRKSix.seed (SDIRKSix.scaleTable γ⁻¹ A)) i=0
    rw [SDIRKSix.seed_scaleTable,map_smul,SDIRKSix.tap_scaleTable _ _ _ (inv_mul_cancel₀ hγ)]
    change (γ⁻¹)^2*(γ⁻¹*SDIRKSix.tapMap A γ (SDIRKSix.seed A) i)=0
    rw [ng,mul_zero,mul_zero]
  change mat B (SDIRKSix.seed B) i-1*SDIRKSix.seed B i=0 at tap
  exact ⟨sg,by simpa [sg] using tap⟩

#print axioms cubic_pure_scaled_quadrature
#print axioms cubic_pure_scaled_seed_advance
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
