module

public import RKCert.ReviewedNative.Chronological.RationalRegularResidueRead
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

public section

/-! # A supported projected block forces one extra clock degree -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K A J κ η : Type*} [Field K] [Fintype A] [Fintype J] [Fintype κ]

/-- In the quotient by the new block's primitive range, a
corrected coupling detecting the head primitive kernel forces
one extra degree. The block variable `v` is the clock-weighted
physical column. Normalize at an actual nonzero head pivot, so
signed grades and zero components need no extra hypotheses. -/
theorem affine_quotient_block_grows_one
    (T D : Matrix κ A K) (Q : Matrix η J K) (E C : Matrix η A K)
    (detect : Disjoint D.mulVecLin.ker C.mulVecLin.ker)
    (u : A → RatFunc K) (v : J → RatFunc K)
    (pen : u∈rationalPencilKernel T D 0)
    (block : rationalRead Q v=rationalRead E u+(RatFunc.X : RatFunc K) • rationalRead C u)
    (d : ℤ) (bound : ∀ i, u i=0 ∨ (u i).intDegree≤d)
    (peak : ∃ i, u i≠0 ∧ (u i).intDegree=d) :
    ∃ j, v j≠0 ∧ d<(v j).intDegree := by
  classical
  by_contra! fail
  obtain ⟨i,i₀,di⟩ := peak
  let R := RatFunc K
  let s := (u i)⁻¹
  let w : A → R := s • u
  let z : J → R := s • v
  let x : R := RatFunc.X
  have s₀ : s≠0 := inv_ne_zero i₀
  have ds : s.intDegree= -d := by change ((u i)⁻¹).intDegree=_; rw [RatFunc.intDegree_inv,di]
  have wreg (j : A) : (w j).intDegree≤0 := by
    change (s*u j).intDegree≤0
    by_cases zero : u j=0
    · rw [zero,mul_zero,RatFunc.intDegree_zero]
    · rw [RatFunc.intDegree_mul s₀ zero,ds]
      have h := (bound j).resolve_left zero
      omega
  have zreg (j : J) : (z j).intDegree≤0 := by
    change (s*v j).intDegree≤0
    by_cases zero : v j=0
    · rw [zero,mul_zero,RatFunc.intDegree_zero]
    · rw [RatFunc.intDegree_mul s₀ zero,ds]
      have h := (fail j zero)
      omega
  have b : rationalRead Q z=rationalRead E w+x • rationalRead C w := by
    simpa only [w,z,x,map_smul,smul_add,smul_comm (RatFunc.X : RatFunc K) s] using
      congrArg (fun a : η → R => s • a) block
  have wp : w∈rationalPencilKernel T D 0 := (rationalPencilKernel T D 0).smul_mem s pen
  have d0 := rationalPencil_regular_constant_kernel T D w wreg wp
  have c0 : infinityResidue ∘ w∈C.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    funext j
    rw [← (rationalRead_regular_residue C w wreg j).2,Pi.zero_apply]
    apply infinityResidue_eq_zero_of_below
    have eq := congrFun b j
    change rationalRead Q z j=rationalRead E w j+x*rationalRead C w j at eq
    have e : rationalRead C w j=x⁻¹*(rationalRead Q z j-rationalRead E w j) := by
      rw [eq,add_sub_cancel_left,← mul_assoc,inv_mul_cancel₀ RatFunc.X_ne_zero,one_mul]
    rw [e]
    have pow : rationalGrowthBelow x⁻¹ 0 := Or.inr (by
      change ((RatFunc.X : R)⁻¹).intDegree<0
      rw [RatFunc.intDegree_inv,RatFunc.intDegree_X]
      decide)
    have reg (j : η) : (rationalRead Q z j-rationalRead E w j).intDegree≤0 := by
      rw [sub_eq_add_neg]
      apply rational_intDegree_add_le_of_nonneg le_rfl (rationalRead_regular_residue Q z zreg j).1
      rw [RatFunc.intDegree_neg]
      exact (rationalRead_regular_residue E w wreg j).1
    simpa only [add_zero] using pow.mul (reg j)
  have zero := Submodule.disjoint_def.mp detect _ d0 c0
  have a : w i=1 := inv_mul_cancel₀ i₀
  have iz := congrFun zero i
  change infinityResidue (w i)=0 at iz
  rw [a,← map_one (RatFunc.C : K →+* R),infinityResidue_const] at iz
  exact one_ne_zero iz

end RKResearch.Certified.Graded.Chronological
