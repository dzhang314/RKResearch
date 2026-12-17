module

import RKCert.ReviewedNative.CausalPureFaceCut
import Lean.Elab.Tactic.Omega

open Polynomial Matrix Module
open RKResearch.Certified.Graded
open RKResearch.Certified.CausalPureFace
open scoped Matrix

#check @Rooted.polynomialPrimitive_mem
#check @Rooted.iteratedScalar_eq_zero_at_paidClean
#print axioms Rooted.polynomialPrimitive_mem
#print axioms Rooted.iteratedScalar_eq_zero_at_paidClean

/-- At the actual sixth or seventh stage of a normalized width-fifteen
tableau, the first-five kernel forces a one- or two-step probe. The
defect saturation and the one-dimensional first-five kernel are inputs;
no Gauss census or scalar elimination is inferred here. -/
theorem widthFifteenRootedFirstFiveProbe
    {K : Type*} [Field K] [CharZero K]
    (L : Matrix (Fin 15) (Fin 15) K) (g f : Fin 15 → K) (p : K[X])
    (strict : ∀ i l, i ≤ l → (L - 1) i l = 0)
    (degree : p.natDegree ≤ 3)
    (paid : f - (fun i => p.eval (nodes L i)) ∈ zeroSpace L 3)
    (firstZeros : ∀ i : Fin 15, i.val < 5 → f i = 0)
    (dirty : ∀ i : Fin 15, i.val < 5 → g i ≠ 0)
    (oneClean : g 5 = 0 ∨ g 6 = 0)
    (defect4 : (treeSpace L 2).map (diag g) = zeroSpace L 4)
    (defect5 : (treeSpace L 3).map (diag g) ≤ zeroSpace L 5)
    (dimE : finrank K (treeSpace L 3) = 6)
    (dimF : finrank K (zeroSpace L 5) = 6)
    (prefixLine : ∀ v ∈ treeSpace L 3, (∀ i : Fin 15, i.val < 5 → v i = 0) →
      ∃ a : K, v = a • f) :
    (primitiveMinusId p).eval (nodes L 5) = 0 ∨
      (primitiveMinusId p).eval (nodes L 6) = 0 ∨
      (primitiveMinusId (primitiveMinusId p)).eval (nodes L 6) = 0 := by
  have clean4 {i : Fin 15} (hi : g i = 0) : ∀ z ∈ zeroSpace L 4, z i = 0 := by
    intro z hz
    rw [← defect4] at hz
    obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hz
    simp [hi]
  by_cases h6 : g 5 = 0
  · left
    exact Rooted.iteratedScalar_eq_zero_at_paidClean L 1 degree paid strict firstZeros 5
      (by decide) (clean4 h6)
  have h7 := oneClean.resolve_left h6
  right
  by_cases hf6 : f 5 = 0
  · left
    have firstZeros' : ∀ i : Fin 15, i.val < 6 → f i = 0 := by
      intro i hi
      by_cases h : i.val < 5
      · exact firstZeros i h
      · have e : i = 5 := Fin.ext (by change i.val = 5; omega)
        simpa only [e] using hf6
    exact Rooted.iteratedScalar_eq_zero_at_paidClean L 1 degree paid strict firstZeros' 6
      (by decide) (clean4 h7)
  right
  let R := (diag g).domRestrict (treeSpace L 3)
  have hj : R.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have z (i : Fin 15) (hi : g i ≠ 0) : v.val i = 0 := by
      have h := congrFun hv i
      change g i * v.val i = 0 at h
      exact (mul_eq_zero.mp h).resolve_left hi
    obtain ⟨a, ha⟩ := prefixLine _ v.property (fun i hi => z i (dirty i hi))
    have hmul : a * f 5 = 0 := by
      rw [← smul_eq_mul, ← Pi.smul_apply, ← ha]
      exact z 5 h6
    have hzero := (mul_eq_zero.mp hmul).resolve_right hf6
    apply Subtype.ext
    simp only [ha,hzero,zero_smul,Submodule.coe_zero]
  have hdim : finrank K ((treeSpace L 3).map (diag g)) = 6 := by
    rw [← LinearMap.range_domRestrict]
    exact (LinearEquiv.ofInjective R (LinearMap.ker_eq_bot.mp hj)).finrank_eq.symm.trans dimE
  have full := Submodule.eq_of_le_of_finrank_le defect5 (dimF.trans_le hdim.ge)
  have clean5 : ∀ z ∈ zeroSpace L 5, z 6 = 0 := by
    intro z hz
    rw [← full] at hz
    obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hz
    simp [h7]
  exact Rooted.iteratedScalar_eq_zero_at_paidClean L 2 degree paid strict firstZeros 6
    (by decide) clean5

#print axioms widthFifteenRootedFirstFiveProbe
