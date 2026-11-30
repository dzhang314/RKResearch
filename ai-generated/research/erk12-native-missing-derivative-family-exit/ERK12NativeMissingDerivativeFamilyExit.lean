module
public import ERK12NativeAnchoredDerivativeFamily
public import ERK12NativeMissingQuadraticRigidity

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A measured missing fixed model with four active peers is
excluded by the exact doubly anchored P2 derivative rigidity. -/
theorem one_missing_model_anchored_derivative_family_false
    {M : Finset K} (five : M.card=5) (x0 : ∀ x ∈ M,x ≠ 0)
    {γ a : K} (γM : γ ∈ M) {z : K→K} (zeroZ : z γ=0)
    (live : ∀ x ∈ M,x ≠ γ→z x ≠ 0) (F : AnchoredDerivativeFamily M a z 2) : False := by
  let S := M.erase γ
  have four : 4 ≤ S.card := by
    change 4 ≤ (M.erase γ).card
    rw [Finset.card_erase_of_mem γM,five]
  have within (x : K) (hx : x ∈ S) : x ∈ M := Finset.mem_of_mem_erase hx
  apply missing_model_quadratic_derivative_family_false S four (a:=a) (x0 γ γM) z
    (fun x hx=>⟨x0 x (within x hx),Finset.ne_of_mem_erase hx,live x (within x hx)
      (Finset.ne_of_mem_erase hx)⟩) F.liftPoly F.liftDegree
  · intro P pd
    rw [eval_mul,eval_pow,eval_X,F.liftRead P pd γ γM,zeroZ,mul_zero,zero_mul]
  · intro P pd
    rw [F.derivativeRead P pd γ γM,zeroZ,zero_mul]
  · intro P pd x hx
    rw [eval_mul,eval_pow,eval_X,F.liftRead P pd x (within x hx)]
  · intro P pd
    exact ⟨F.derivPoly P,F.derivDegree P pd,fun x hx=>F.derivativeRead P pd x (within x hx)⟩

#print axioms one_missing_model_anchored_derivative_family_false
end
end RKResearch.Certified.Graded.ERK12
end
