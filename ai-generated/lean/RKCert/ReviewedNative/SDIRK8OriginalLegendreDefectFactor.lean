module

public import RKCert.ReviewedNative.SDIRK8QuarticLegendrePure
public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.GradedSeparation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Stage-level Legendre factorization. The image statement uses only
injectivity on the four-dimensional source; nowhere-zero components
are a sufficient condition on the actual tableau. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre
open Module MidpointFour
open scoped BigOperators Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

omit [CharZero K] in
theorem quartic_image_of_injective (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (nz : ∀ i,A i i≠0) {d : Fin s→K} (pure : d∈zeroSpace A 2)
    (injective : Function.Injective ((diag d).comp (treeSpace A 2).subtype)) :
    (treeSpace A 2).map (diag d)=zeroSpace A 4 := by
  have ranks:=quartic_image_of_ten o w lo nz
  have inclusion : (treeSpace A 2).map (diag d) ≤ zeroSpace A 4 := by
    rintro _ ⟨f,hf,rfl⟩
    exact zeroSpace_mul_treeSpace o (by decide : 2+1≤8) pure hf
  apply Submodule.eq_of_le_of_finrank_eq inclusion
  have rangeEq : ((diag d).comp (treeSpace A 2).subtype).range=(treeSpace A 2).map (diag d) := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [←rangeEq,LinearMap.finrank_range_of_inj injective,ranks.2.1,ranks.2.2]

omit [CharZero K] in
theorem mul_injective_on_stages {d : Fin s→K} (live : ∀ i,d i≠0) : Function.Injective (diag d) := by
  intro x y e
  funext i
  exact mul_left_cancel₀ (live i) (congrFun e i)

theorem quartic_factor (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (nz : ∀ i,A i i≠0) {d : Fin s→K} (pure : d∈zeroSpace A 2) (live : ∀ i,d i≠0) :
    ∃ a₀ a₁ a₂ B : K,∀ i,gauss (nodes A i)=d i*(a₀+a₁*nodes A i+a₂*(nodes A i)^2+B*d i) := by
  have ranks:=quartic_image_of_ten o w lo nz
  have dim2:=treeSpace_rank_eq_of_separation o (q:=2) (by decide) (coeff_separated o (by decide))
  have nonempty : 0<s := by
    have h:=Submodule.finrank_le (treeSpace A 2)
    rw [ranks.2.1,Module.finrank_fin_fun] at h
    omega
  have dn : d≠0 := fun z=>live ⟨0,nonempty⟩ (congrFun z _)
  have line : zeroSpace A 2=K ∙ d := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem ..).mpr pure)
    rw [finrank_span_singleton dn]
    omega
  have image:=quartic_image_of_injective o w lo nz pure
    ((mul_injective_on_stages live).comp Subtype.val_injective)
  have lp:=gauss_pure o w lo nz
  rw [←image] at lp
  obtain ⟨x,hx,stage⟩:=lp
  rw [treeSpace_coeff_sup o (by decide : 2+1≤8),line] at hx
  obtain ⟨f,⟨a,rfl⟩,t,ht,hx⟩:=Submodule.mem_sup.mp hx
  obtain ⟨B,rfl⟩:=Submodule.mem_span_singleton.mp ht
  refine ⟨a 0,a 1,a 2,B,?_⟩
  intro i
  rw [←hx] at stage
  have xi:=(congrFun stage i).symm
  simp only [diag_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,coeffEval_apply,
    normTree_clockTree,Finset.sum_apply] at xi
  simpa [Fin.sum_univ_succ,add_assoc] using xi

def normalizedDefect (A : Matrix (Fin s) (Fin s) K) (g : K) (i : Fin s) :=
  monomialStageDefect A 1 i / g^2

theorem normalized_factor (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    {g : K} (ng : g≠0) (hd : ∀i,A i i=g) (dirty : ∀i,monomialStageDefect A 1 i≠0) :
    ∃ a₀ a₁ a₂ B : K,∀ i,gauss (nodes A i)=
      normalizedDefect A g i*(a₀+a₁*nodes A i+a₂*(nodes A i)^2+B*normalizedDefect A g i) := by
  have defeq : normalizedDefect A g = (g^2)⁻¹ • monomialStageDefect A 1 := by
    funext i
    exact div_eq_inv_mul _ _
  have member : normalizedDefect A g∈zeroSpace A 2 := by
    rw [defeq]
    exact (zeroSpace A 2).smul_mem _ (monomialStageDefect_mem A 1)
  exact quartic_factor o w lo (fun i=>(hd i).trans_ne ng) member
    (fun i=>div_ne_zero (dirty i) (pow_ne_zero _ ng))

end RKResearch.Certified.Graded.DepthNine.Legendre
