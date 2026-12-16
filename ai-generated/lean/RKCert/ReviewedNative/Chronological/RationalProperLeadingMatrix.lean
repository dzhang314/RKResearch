module

public import RKCert.ReviewedNative.Chronological.RationalInfinityResidue
public import RKCert.ReviewedNative.Chronological.RationalTerminalErrors
import Lean.Elab.Tactic.Omega

public section

/-! # Degree-two attainment forces an injective proper leading matrix -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix
open scoped BigOperators Classical

variable {K ι β : Type*} [Field K] [Fintype β]

/-- Scalar multiplier extracting quadratic growth as a regular value. -/
noncomputable def quadraticGrowthScale (K : Type*) [Field K] : RatFunc K :=
  (RatFunc.X : RatFunc K)⁻¹ * (RatFunc.X : RatFunc K)⁻¹

/-- The quadratic normalization is literally the inverse-square
parameter, also for the first translated coefficient. -/
theorem quadraticGrowthScale_eq (K : Type*) [Field K] :
    quadraticGrowthScale K=(RatFunc.X : RatFunc K)⁻¹*(RatFunc.X : RatFunc K)⁻¹ := by
  rw [quadraticGrowthScale]

theorem quadraticGrowthScale_ne_zero : quadraticGrowthScale K ≠ 0 :=
  mul_ne_zero (inv_ne_zero RatFunc.X_ne_zero) (inv_ne_zero RatFunc.X_ne_zero)

theorem quadraticGrowthScale_intDegree : (quadraticGrowthScale K).intDegree = -2 := by
  unfold quadraticGrowthScale
  rw [RatFunc.intDegree_mul (inv_ne_zero RatFunc.X_ne_zero) (inv_ne_zero RatFunc.X_ne_zero),
    RatFunc.intDegree_inv,RatFunc.intDegree_X]
  decide

private theorem quadraticGrowthScale_regular {f : RatFunc K} (hf : f.intDegree ≤ 2) :
    (quadraticGrowthScale K*f).intDegree ≤ 0 :=
  rational_intDegree_mul_le_of_nonneg (by decide : 0 ≤ (-2:ℤ)+2)
    quadraticGrowthScale_intDegree.le hf

private theorem quadraticGrowthScale_residue_shift {f : RatFunc K} (hf : f.intDegree ≤ 2) :
    infinityResidue (quadraticGrowthScale K * parameterShift (1:K) f) =
      infinityResidue (quadraticGrowthScale K*f) := by
  let scale := quadraticGrowthScale K
  let σ := parameterShift (1:K)
  have r : (scale*f).intDegree ≤ 0 := quadraticGrowthScale_regular hf
  have rs : (scale*σ f).intDegree ≤ 0 := quadraticGrowthScale_regular (by rwa [parameterShift_intDegree])
  have d : rationalGrowthBelow (σ scale-scale) (-2) := by
    by_cases z : σ scale-scale=0
    · exact Or.inl z
    · have lt := parameterShift_sub_intDegree_lt (1:K) scale z
      change (σ scale-scale).intDegree < (quadraticGrowthScale K).intDegree at lt
      rw [quadraticGrowthScale_intDegree] at lt
      exact Or.inr lt
  have small := (show rationalGrowthBelow (scale-σ scale) (-2) from by simpa only [neg_sub] using d.neg).mul
    (show (σ f).intDegree ≤ 2 from by rwa [parameterShift_intDegree])
  calc
    _ = infinityResidue (σ (scale*f)) := by
      apply infinityResidue_eq_of_below_sub rs (by rwa [parameterShift_intDegree])
      rw [map_mul,← sub_mul]
      exact small
    _ = _ := infinityResidue_shift 1 r

/-- The literal leading basis on proper-clock rows. -/
noncomputable def properQuadraticLeading (clk : ι → K) (U : Matrix ι β (RatFunc K)) :
    Matrix {i : ι // clk i ≠ 0} β K :=
  Matrix.of fun i j => infinityResidue (quadraticGrowthScale K * U i.val j)

/-- The leading transfer matrix is the residue of its regular entries. -/
noncomputable def regularTransferLeading (G : Matrix β β (RatFunc K)) : Matrix β β K :=
  G.map infinityResidue

omit [Fintype β] in
/-- Entry formula for the opaque proper quadratic leading matrix. -/
@[simp] theorem properQuadraticLeading_apply (clk : ι → K)
    (U : Matrix ι β (RatFunc K)) (i : {i : ι // clk i ≠ 0}) (j : β) :
    properQuadraticLeading clk U i j = infinityResidue (quadraticGrowthScale K * U i.val j) := by
  rw [properQuadraticLeading,Matrix.of_apply]

omit [Fintype β] in
/-- Entry formula for the opaque leading transfer. -/
@[simp] theorem regularTransferLeading_apply (G : Matrix β β (RatFunc K)) (i j : β) :
    regularTransferLeading G i j = infinityResidue (G i j) := by
  rw [regularTransferLeading,Matrix.map_apply]

/-- If every nonzero constant column combination attains degree two
on a proper clock, the extracted leading map is injective. The
regular shift law intertwines this map with a nonzero diagonal,
so the transfer's constant term is already invertible. -/
theorem proper_quadratic_leading_transfer [Fintype ι] [DecidableEq β]
    (clk : ι → K) (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (regG : ∀ i j, (G i j).intDegree ≤ 0)
    (shift : ∀ i, rationalRowShift G (U i) - clk i • U i ∈ regularRationalRows K β)
    (cap : ∀ i, clk i ≠ 0 → ∀ j, (U i j).intDegree ≤ 2)
    (peak : ∀ a : β → K, a ≠ 0 → ∃ i, clk i ≠ 0 ∧
      (U.mulVecLin (algebraMap K (RatFunc K) ∘ a) i).intDegree = 2) :
    let W := properQuadraticLeading clk U
    let G₀ := regularTransferLeading G
    let C₀ := diagonal (fun i : {i : ι // clk i ≠ 0} => clk i.val)
    Function.Injective W.mulVecLin ∧ IsUnit G₀ ∧ W*G₀ = C₀*W := by
  classical
  intro W G₀ C₀
  let scale := quadraticGrowthScale K
  let σ := parameterShift (1:K)
  have lambdaSmall : rationalGrowthBelow scale 0 :=
    Or.inr (show (quadraticGrowthScale K).intDegree < 0 from by rw [quadraticGrowthScale_intDegree]; decide)
  have intertwine : W*G₀=C₀*W := by
    apply Matrix.ext
    intro i j
    let f : β → RatFunc K := fun k => (scale*σ (U i.val k))*G k j
    have regf (k : β) : (f k).intDegree ≤ 0 :=
      rational_intDegree_mul_le_of_nonneg le_rfl
        (quadraticGrowthScale_regular (by rw [parameterShift_intDegree]; exact cap i.val i.property k))
        (regG k j)
    have sumEq : scale * rationalRowShift G (U i.val) j = ∑ k, f k := by
      change scale * (∑ k, σ (U i.val k)*G k j) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)
    obtain ⟨regL, lhs⟩ := infinityResidue_sum Finset.univ f (fun k _ => regf k)
    rw [← sumEq] at regL lhs
    have ureg : (scale*U i.val j).intDegree ≤ 0 := quadraticGrowthScale_regular (cap i.val i.property j)
    have regR : (scale*(RatFunc.C (clk i.val)*U i.val j)).intDegree ≤ 0 := by
      rw [mul_left_comm]
      exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le ureg
    have err := (mem_regularRationalRows _).mp (shift i.val) j
    rw [Pi.sub_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul] at err
    have small := lambdaSmall.mul err
    have equal := infinityResidue_eq_of_below_sub regL regR
      (by rwa [← mul_sub])
    rw [lhs] at equal
    calc
      _ = ∑ k, infinityResidue (f k) := by
        change (∑ k, W i k*G₀ k j) = _
        refine Finset.sum_congr rfl (fun k _ => ?_)
        change infinityResidue (scale*U i.val k)*infinityResidue (G k j) = _
        rw [show f k=(scale*σ (U i.val k))*G k j from rfl,
          infinityResidue_mul (quadraticGrowthScale_regular
            (by rw [parameterShift_intDegree]; exact cap i.val i.property k)) (regG k j),
          quadraticGrowthScale_residue_shift (cap i.val i.property k)]
      _ = _ := by
        rw [equal,mul_left_comm,infinityResidue_mul (RatFunc.intDegree_C _).le ureg,
          infinityResidue_const,Matrix.diagonal_mul]
        rfl
  have inj : Function.Injective W.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro a ha
    apply (Submodule.mem_bot K).mpr
    by_contra a0
    obtain ⟨i,proper,endpoint⟩ := peak a a0
    let k : {i : ι // clk i ≠ 0} := ⟨i,proper⟩
    let x := U.mulVecLin (algebraMap K (RatFunc K) ∘ a) i
    have x0 : x ≠ 0 := by
      intro z
      change x.intDegree=2 at endpoint
      rw [z,RatFunc.intDegree_zero] at endpoint
      omega
    have xd : (scale*x).intDegree=0 := by
      change x.intDegree=2 at endpoint
      rw [RatFunc.intDegree_mul quadraticGrowthScale_ne_zero x0,quadraticGrowthScale_intDegree,endpoint]
      decide
    have eq : infinityResidue (scale*x) = W.mulVecLin a k := by
      let term : β → RatFunc K := fun j => (scale*U i j)*RatFunc.C (a j)
      have split : scale*x = ∑ j, term j := by
        change scale*(∑ j, U i j * algebraMap K (RatFunc K) (a j)) = _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [RatFunc.algebraMap_eq_C,← mul_assoc])
      have regular (j) : (term j).intDegree ≤ 0 := rational_intDegree_mul_le_of_nonneg le_rfl
        (quadraticGrowthScale_regular (cap i proper j)) (RatFunc.intDegree_C _).le
      rw [split,(infinityResidue_sum Finset.univ term (fun j _ => regular j)).2]
      change _ = ∑ j, infinityResidue (scale*U i j)*a j
      apply Finset.sum_congr rfl
      intro j _
      change infinityResidue ((scale*U i j)*RatFunc.C (a j)) = _
      rw [infinityResidue_mul (quadraticGrowthScale_regular (cap i proper j)) (RatFunc.intDegree_C _).le,
        infinityResidue_const]
    exact infinityResidue_ne_zero_of_degree_zero (mul_ne_zero quadraticGrowthScale_ne_zero x0) xd
      (eq.trans (congrFun (LinearMap.mem_ker.mp ha) k))
  refine ⟨inj,Matrix.mulVec_injective_iff_isUnit.mp ?_,intertwine⟩
  change Function.Injective G₀.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro a ha
  have law := congrArg (fun V : Matrix {i : ι // clk i ≠ 0} β K => V.mulVecLin a) intertwine
  rw [Matrix.mulVecLin_mul,LinearMap.comp_apply,LinearMap.mem_ker.mp ha,map_zero,
    Matrix.mulVecLin_mul,LinearMap.comp_apply] at law
  have z : W.mulVecLin a = 0 := by
    funext i
    have eq := congrFun law.symm i
    change (C₀ *ᵥ W.mulVecLin a) i = 0 at eq
    rw [Matrix.mulVec_diagonal] at eq
    exact (mul_eq_zero.mp eq).resolve_left i.property
  exact (Submodule.mem_bot K).mpr (inj (by rw [z,map_zero]))

end RKResearch.Certified.Graded.Chronological
