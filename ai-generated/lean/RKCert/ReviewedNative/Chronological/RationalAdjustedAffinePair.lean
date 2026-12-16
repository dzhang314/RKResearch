module

public import RKCert.ReviewedNative.Chronological.RationalRegularResidueRead
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # A regular independent affine pair gives a scalar shift -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K β : Type*} [Field K] [Fintype β] [DecidableEq β]

private theorem affine_degree (y c : K) (c₀ : c≠0) :
    (RatFunc.C y-RatFunc.C c*RatFunc.X).intDegree=1 := by
  have e : RatFunc.C y-RatFunc.C c*RatFunc.X =
      RatFunc.C (-c)*parameterShift (-y/c) (RatFunc.X : RatFunc K) := by
    rw [parameterShift_X,RatFunc.algebraMap_eq_C,mul_add,← map_mul,map_neg]
    have s : -c*(-y/c)=y := by field_simp [c₀]
    rw [s]
    ring
  have u : RatFunc.C (-c)≠0 :=
    fun h => neg_ne_zero.mpr c₀ (RatFunc.C_injective (h.trans (map_zero _).symm))
  have v : parameterShift (-y/c) (RatFunc.X : RatFunc K)≠0 :=
    fun h => RatFunc.X_ne_zero ((parameterShift (-y/c)).injective (h.trans (map_zero _).symm))
  rw [e,RatFunc.intDegree_mul u v,RatFunc.intDegree_C,parameterShift_intDegree,
    RatFunc.intDegree_X,zero_add]

private theorem coeffs_zero_of_affine_zero {y c : K}
    (zero : RatFunc.C y-RatFunc.C c*RatFunc.X=0) : y=0 ∧ c=0 := by
  have c₀ : c=0 := by
    by_contra nz
    have d := affine_degree y c nz
    rw [zero,RatFunc.intDegree_zero] at d
    exact (by decide : (0:ℤ)≠1) d
  rw [c₀,map_zero,zero_mul,sub_zero,← map_zero (RatFunc.C : K →+* RatFunc K)] at zero
  exact ⟨RatFunc.C_injective zero,c₀⟩

/-- The first adjusted nonzero row and its original error line
form an independent affine pair. The normalized row has the
same rational right shift as before: its scalar multiplier has
numerator proportional to the parameter, and its denominator
is the shifted affine factor with nonzero slope. -/
theorem rational_adjusted_affine_pair
    (G : Matrix β β (RatFunc K)) (unit : IsUnit G)
    (regG : ∀ i j, (G i j).intDegree≤0) (l z : β → RatFunc K)
    (regL : ∀ j, (l j).intDegree≤0) (resL : (infinityResidue ∘ l)≠0)
    (nz : z≠0) (y c α δ : K) :
    let X : RatFunc K := RatFunc.X
    let A := RatFunc.C y-RatFunc.C c*X
    let B := RatFunc.C α*X-RatFunc.C δ
    A • z=B • l → rationalRowShift G z=y • z+δ • l →
    let Δ := y*α-c*δ
    Δ≠0 ∧ α≠0 ∧ ∃ f : β → RatFunc K, f≠0 ∧
      l=A • f ∧ z=B • f ∧
      parameterShift (1:K) B • rationalRowShift G f=(X*RatFunc.C Δ) • f := by
  classical
  intro X A B lin clock Δ
  obtain ⟨j,j₀⟩ : ∃ j, infinityResidue (l j)≠0 := by
    by_contra! zero
    exact resL (funext zero)
  have l₀ : l≠0 := by
    intro eq
    apply j₀
    rw [eq,Pi.zero_apply]
    exact infinityResidue_eq_zero_of_below (Or.inl rfl)
  have shiftZero (h : rationalRowShift G z=0) : z=0 := by
    have rows : (parameterShift (1:K) ∘ z)=0 :=
      Matrix.vecMul_injective_iff_isUnit.mpr unit ((rationalRowShift_apply _ _).symm.trans
        (h.trans (Matrix.zero_vecMul G).symm))
    funext i
    apply (parameterShift (1:K)).injective
    exact (congrFun rows i).trans (map_zero _).symm
  have a₀ : A≠0 := by
    intro zero
    obtain ⟨y₀,c₀⟩ := coeffs_zero_of_affine_zero zero
    have b₀ : B=0 := (smul_eq_zero.mp (by rwa [zero,zero_smul,eq_comm] at lin)).resolve_right l₀
    have bc : RatFunc.C δ-RatFunc.C α*RatFunc.X=0 := by
      change RatFunc.C α*RatFunc.X-RatFunc.C δ=0 at b₀
      exact sub_eq_zero.mpr (sub_eq_zero.mp b₀).symm
    obtain ⟨δ₀,_⟩ := coeffs_zero_of_affine_zero bc
    exact nz (shiftZero (by simpa only [y₀,δ₀,zero_smul,add_zero] using clock))
  have combine : RatFunc.C y*B+A*RatFunc.C δ=X*RatFunc.C Δ := by
    dsimp only [A,B,Δ]
    rw [map_sub,map_mul,map_mul]
    ring
  have delta₀ : Δ≠0 := by
    intro zero
    have kill : A • rationalRowShift G z=0 := by
      calc
        _ = RatFunc.C y • (A • z)+(A*RatFunc.C δ) • l := by
          rw [clock,smul_add]
          funext i
          simp only [Pi.add_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul,smul_eq_mul]
          ring
        _ = (RatFunc.C y*B+A*RatFunc.C δ) • l := by rw [lin,smul_smul,add_smul]
        _ = 0 := by rw [combine,zero,map_zero,mul_zero,zero_smul]
    exact nz (shiftZero ((smul_eq_zero.mp kill).resolve_left a₀))
  have α₀ : α≠0 := by
    intro zero
    have c₀ : c≠0 := by
      intro eq
      apply delta₀
      simp [Δ,zero,eq]
    have δ₀ : δ≠0 := by
      intro eq
      apply delta₀
      simp [Δ,zero,eq]
    have da : A.intDegree=1 := affine_degree y c c₀
    have bC : B=RatFunc.C (-δ) := by simp [B,zero]
    have zsmall (i : β) : rationalGrowthBelow (z i) 0 := by
      by_cases zi : z i=0
      · exact Or.inl zi
      have v := congrFun lin i
      change A*z i=B*l i at v
      rw [bC] at v
      have d := rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C (-δ)).le (regL i)
      rw [← v,RatFunc.intDegree_mul a₀ zi,da] at d
      exact Or.inr (by omega)
    have zr : (infinityResidue ∘ z)=0 := funext fun i => infinityResidue_eq_zero_of_below (zsmall i)
    have zreg (i : β) : (z i).intDegree≤0 := by
      rcases zsmall i with h | h
      · simp [h]
      · exact h.le
    have er : rationalRowShift G z-y • z=δ • l := by rw [clock,add_sub_cancel_left]
    have e := rationalRowShift_regular_constant G regG z zreg y
    rw [er,zr,zero_vecMul,smul_zero,sub_zero] at e
    have v := congrFun e j
    change infinityResidue (δ • l j)=0 at v
    rw [RatFunc.smul_eq_C_mul,infinityResidue_mul (RatFunc.intDegree_C _).le (regL j),infinityResidue_const] at v
    exact j₀ ((mul_eq_zero.mp v).resolve_left δ₀)
  let f := A⁻¹ • l
  have lf : l=A • f := by rw [show f=A⁻¹ • l from rfl,smul_smul,mul_inv_cancel₀ a₀,one_smul]
  have zf : z=B • f := by
    calc
      z = A⁻¹ • (A • z) := by rw [smul_smul,inv_mul_cancel₀ a₀,one_smul]
      _ = B • f := by
        rw [lin,smul_smul,show f=A⁻¹ • l from rfl,smul_smul,mul_comm A⁻¹ B]
  refine ⟨delta₀,α₀,f,fun eq => l₀ (by rw [lf,eq,smul_zero]),lf,zf,?_⟩
  calc
    _ = rationalRowShift G z := (rationalRowShift_smul G B f).symm.trans
      (congrArg (rationalRowShift G) zf).symm
    _ = (RatFunc.C y*B+A*RatFunc.C δ) • f := by
      conv_lhs => rw [clock,zf,lf]
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul,smul_eq_mul]
      ring
    _ = _ := by rw [combine]

end RKResearch.Certified.Graded.Chronological
