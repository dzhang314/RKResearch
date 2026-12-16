module

public import RKCert.ReviewedNative.Chronological.AnchoredRationalBlockEquation
public import RKCert.ReviewedNative.Chronological.RationalQuotientBlockGrowth
import Lean.Elab.Tactic.Omega

public section

/-! # One proper-clock degree on an actual supported interval -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module

variable {K : Type*} [Field K] {n b c : ℕ}

/-- The actual primitive pencil grows by at least one degree on a
supported physical interval, including a short interval. Quotient
only by the literal block primitive's range; no full-block
square-zero or equal-image/kernel assumption is needed. -/
theorem physicalPrefix_supported_block_clock_growth {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) (Fin n) K) (lower : ∀ i j, i.val < j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (bc : b≤c) (b0 : 0<b)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (detect : Disjoint (prefixErrors W c) (physicalPrefixRestriction bc).ker)
    (support : ∀ w∈(prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion bc=0)
    (z : PhysicalPrefix n c → RatFunc K) :
    let y := fun i : PhysicalInterval n b c => clk i.val
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    z∈rationalPencilKernel T D 0 →
    ∀ d : ℤ, (∀ i, z (physicalPrefixInclusion bc i)=0 ∨
        (z (physicalPrefixInclusion bc i)).intDegree≤d) →
      (∃ i, z (physicalPrefixInclusion bc i)≠0 ∧ (z (physicalPrefixInclusion bc i)).intDegree=d) →
      ∃ j, y j • z (physicalIntervalInclusion b0 j)≠0 ∧
        d<(y j • z (physicalIntervalInclusion b0 j)).intDegree := by
  classical
  intro y D T pen d bound peak
  let I := PhysicalPrefix n b
  let J := PhysicalInterval n b c
  let h := physicalPrefixInclusion (n := n) bc
  let f := physicalIntervalInclusion (n := n) (c := c) b0
  let R := RatFunc K
  let X : R := RatFunc.X
  let C := diagonal y
  let Λ := (Module.finBasis K ((I → K) ⧸ prefixErrors W b)).equivFun
  let T' := (Λ.toLinearMap.comp (prefixClock clk W b)).toMatrix'
  let D' := (Λ.toLinearMap.comp (prefixPrimitive M W b)).toMatrix'
  let B : Matrix J J K := M.submatrix Subtype.val Subtype.val
  let B₀ := M.submatrix (Subtype.val : J → Fin n) (Subtype.val : I → Fin n)
  let B₁ : Matrix I I K := M.submatrix Subtype.val Subtype.val
  let C₁ := diagonal (fun i : I => clk i.val)
  let Y := LinearMap.range B.mulVecLin
  let ΛB := (Module.finBasis K ((J → K) ⧸ Y)).equivFun
  let Q := (ΛB.toLinearMap.comp Y.mkQ).toMatrix'
  obtain ⟨E,into,exactOn,sectionOn⟩ := exists_physicalPrefix_error_lift W bc detect
  let F := E.toMatrix'.submatrix f id
  let A := B₀-F*B₁
  let u := z ∘ h
  let v := z ∘ f
  have qB : Q*B=0 := by
    apply Matrix.toLin'.injective
    change (Q*B).mulVecLin=(0 : Matrix _ J K).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
    apply LinearMap.ext
    intro v
    change Q *ᵥ (B.mulVecLin v)=0
    rw [LinearMap.toMatrix'_mulVec]
    change ΛB (Y.mkQ (B.mulVecLin v))=0
    have z : Y.mkQ (B.mulVecLin v)=0 :=
      (Submodule.Quotient.mk_eq_zero Y).mpr (LinearMap.mem_range_self B.mulVecLin v)
    rw [z,map_zero]
  have chartKer : D'.mulVecLin.ker=(prefixPrimitive M W b).ker := by
    have eq : D'.mulVecLin=Λ.toLinearMap.comp (prefixPrimitive M W b) :=
      LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
    rw [eq,LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr Λ.injective)]
  have chartQ : Q.mulVecLin=ΛB.toLinearMap.comp Y.mkQ :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
  have coupling : Disjoint D'.mulVecLin.ker (Q*A).mulVecLin.ker := by
    rw [chartKer,Matrix.mulVecLin_mul,chartQ,LinearMap.comp_assoc,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr ΛB.injective)]
    exact physicalPrefix_supported_quotient_coupling_detect M lower W bc b0 E into sectionOn support
  obtain ⟨earlier,block⟩ := physicalPrefix_rational_block_equation M lower clk W bc b0 L Λ E exactOn z pen
  have raw : rationalRead C v-X • rationalRead B v=rationalRead (F*C₁) u+X • rationalRead A u := block
  have final : rationalRead Q (fun j => y j • v j)=rationalRead (Q*(F*C₁)) u+X • rationalRead (Q*A) u := by
    have eq := congrArg (rationalRead Q) raw
    rw [map_sub,map_smul,map_add,map_smul,← LinearMap.comp_apply,← rationalRead_mul,
      ← LinearMap.comp_apply,← rationalRead_mul,qB,rationalRead_zero,LinearMap.zero_apply,smul_zero,sub_zero,
      ← LinearMap.comp_apply,← rationalRead_mul,← LinearMap.comp_apply,← rationalRead_mul] at eq
    have cv : (fun j => y j • v j)=rationalRead C v :=
      funext fun j => (rationalRead_diagonal_apply y v j).symm
    rwa [cv,← LinearMap.comp_apply,← rationalRead_mul]
  exact affine_quotient_block_grows_one T' D' Q (Q*(F*C₁)) (Q*A) coupling u (fun j => y j • v j)
    earlier final d bound peak

end RKResearch.Certified.Graded.Chronological
