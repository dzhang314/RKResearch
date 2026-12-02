module

public import ERK12WidthEighteenMinimumStableDelayedRetraction
public import ERK12WidthEighteenMinimumResidualRawStrata

import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Original marker normalization and the quadratic head numerator -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial Module RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The true original marker gives the fixed degree-six model
plus an actual pure correction in the length-two one-escape head.
On every strictly earlier physical row the marker term vanishes.
No representation at degree seven is inferred. -/
theorem actual_minimum_stable_retained_marker_head_normal_form
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {Q : SharpPaidRetraction A b} {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {T : Fin 18→K} (M : MinimumStableRetainedUnitMarker A b Q cut T)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (H : MinimumLiveHead A 2 U w) :
    ∃ g∈U,∃ P : K[X],P.degree<(3 : WithBot ℕ) ∧
      unitSixModel A=(42*row b T)⁻¹•T+(g+weightedEval (nodes A) w P) ∧
      (∀ i,i<cut→unitSixModel A i=g i+P.eval (nodes A i)*w i) := by
  let a : K := 42*row b T
  have nonzero : a≠0 := mul_ne_zero (by norm_num) M.mass
  have consumed := actual_minimum_stable_retained_unit_marker_model strict ho C M
  change T-a•unitSixModel A∈zeroSpace A 6 at consumed
  have normalized := (zeroSpace A 6).smul_mem a⁻¹ consumed
  rw [smul_sub,smul_smul,inv_mul_cancel₀ nonzero,one_smul] at normalized
  have opposite : unitSixModel A-a⁻¹•T∈zeroSpace A 6 := by
    rw [←neg_sub]
    exact (zeroSpace A 6).neg_mem normalized
  rw [H.six] at opposite
  obtain ⟨g,gU,P,dP,eq⟩ := HeadFiber.exists_poly opposite
  have form : unitSixModel A=a⁻¹•T+(g+weightedEval (nodes A) w P) := by
    calc
      _ = a⁻¹•T+(unitSixModel A-a⁻¹•T) := by
        rw [add_comm (a⁻¹•T),sub_add_cancel]
      _ = _ := by rw [eq]
  refine ⟨g,gU,P,dP,form,?_⟩
  intro i before
  have zero : T i=0 := M.late i (fun yes=>(not_lt_of_ge
    (mem_retainedAtOrAfter.mp yes).2) before)
  exact (by simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero,mul_zero,zero_add,
    weightedEval_apply] using congrFun form i)

/-- With zero quadratic numerator, every earlier living unit site
is forbidden, and all living nonunit sites are zeros of the fixed
numerical clock model. The unit weight is a genuinely pooled mass. -/
theorem actual_minimum_stable_zero_marker_numerator_living_grid
    (ho : HasOrder 12 A b) {Q : SharpPaidRetraction A b} {cut : Fin 18}
    {T : Fin 18→K} (M : MinimumStableRetainedUnitMarker A b Q cut T)
    {g : Fin 18→K} (raw : g∈ghostSpace b)
    (zeroNumerator : unitSixModel A=(42*row b T)⁻¹•T+g) :
    (∀ i,b i≠0→nodes A i≠1→unitSixModel A i=0) ∧
      (∀ i,i<cut→b i≠0→nodes A i≠1) ∧
      (∑ i,(if nodes A i=1 then b i else 0))=(1 : K)/42 := by
  have atOne {i : Fin 18} (ic : nodes A i=1) : unitSixModel A i=1 := by
    rw [unitSixModel_at,ic]
    norm_num
  have off (i : Fin 18) (bi : b i≠0) (nonunit : nodes A i≠1) : unitSixModel A i=0 := by
    have gi := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left bi
    have Ti := M.livingUnit i bi nonunit
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Ti,gi,mul_zero,add_zero]
      using congrFun zeroNumerator i
  refine ⟨off,?_,?_⟩
  · intro i early bi ic
    have gi := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left bi
    have Ti := M.late i (fun yes=>(not_lt_of_ge (mem_retainedAtOrAfter.mp yes).2) early)
    have val := congrFun zeroNumerator i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Ti,gi,mul_zero,add_zero,atOne ic] at val
    exact one_ne_zero val
  · have moment := paid_unitSixModel_probe ho (0:Fin 6)
    have grid : probe A b 0 (unitSixModel A)=(∑ i,if nodes A i=1 then b i else 0) := by
      simp only [probe,row_apply,dotProduct,pow_zero,mul_one]
      apply Finset.sum_congr rfl
      intro i _
      by_cases ab : nodes A i=1
      · rw [atOne ab,mul_one,ite_eq_left ab]
      · rw [ite_eq_right ab]
        by_cases bi : b i=0
        · rw [bi,zero_mul]
        · rw [off i bi ab,mul_zero]
    change probe A b 0 (unitSixModel A)=(1:K)/42 at moment
    rwa [grid] at moment

#print axioms actual_minimum_stable_retained_marker_head_normal_form
#print axioms actual_minimum_stable_zero_marker_numerator_living_grid

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
