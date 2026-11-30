module
public import RKCert.Research.SDIRKNineStageOrderSevenQuadratic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.SDIRKNineStageOrderSevenQuadratic

/-- A real specialization of the independently kernel-checked literal
quadratic witness. The same reviewed order definition counts every tree
through seven; the literal next-order defect excludes HasOrder 8. -/
theorem exists_real_strict_sdirk9_order7_exact :
    ∃ (A : Matrix (Fin 9) (Fin 9) ℝ) (b : Fin 9→ℝ) (γ : ℝ),
      A.IsLowerTriangular ∧ (∀ i,A i i=γ) ∧ γ≠0 ∧ γ=1/4 ∧
      HasOrder 7 A b ∧ ¬HasOrder 8 A b := by
  let ρ : ℝ := Real.sqrt (radicand:ℝ)
  have hp : 0≤(radicand:ℝ) := by norm_num [radicand]
  have hr : ρ*ρ=(radicand:ℝ) := Real.mul_self_sqrt hp
  have hd : IsUnit (aDen:ℝ) := isUnit_iff_ne_zero.mpr (by norm_num [aDen])
  have he : IsUnit (bDen:ℝ) := isUnit_iff_ne_zero.mpr (by norm_num [bDen])
  have hn : (defectNorm:ℝ)≠0 := by norm_num [defectNorm]
  obtain ⟨A,b,γ,hA,hD,hγ,h4,h7,h8⟩ := exists_exact_of_root hr hd he hn
  exact ⟨A,b,γ,hA,hD,hγ.ne_zero,by linarith,h7,h8⟩

#print axioms exists_real_strict_sdirk9_order7_exact

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
