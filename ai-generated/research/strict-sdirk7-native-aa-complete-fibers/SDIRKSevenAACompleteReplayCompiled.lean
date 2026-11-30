module
public import SDIRKSevenAAAllFiberReplaysCompiled
public import SDIRKSevenAAPrimaryCoeffCompiled
public import SDIRKSevenAAFourCompiled
public import SDIRKSevenAASecondaryDCompiled
public import SDIRKSevenAASecondaryHCompiled
public import SDIRKSevenAALeaderCompiled
public import SDIRKSevenAAPowerJetCompiled
public import SDIRKSevenAAHensel3Compiled
public import SDIRKSevenAASpectral101NormalizeCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

theorem aaJointSReplays_compiled : AAJointSReplays :=
  ⟨primaryCoeffCompiled,fourCompiledReceipt,secondaryDCompiledReceipt,secondaryHCompiledReceipt,
    leaderCompiledReceipt,hensel0CompiledReceipt,hensel1CompiledReceipt,hensel3CompiledReceipt,
    hensel4CompiledReceipt,res101SmallCompiled,res101MediumCompiled,res101WideCompiled,res101SampleCompiled⟩

variable {K : Type} [Field K] [CharZero K]

/-- Optional finished guarded chart, using only the preceding finite
leaves for the compiler part. The tableau coefficients are arbitrary
characteristic-zero field elements, never compiler inputs. -/
theorem actual_guarded_AA_no_order_compiled
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False :=
  actual_guarded_AA_no_order_of_compiled_fibers aaJointSReplays_compiled
    ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2

#print axioms aaJointSReplays_compiled
#print axioms actual_guarded_AA_no_order_compiled

end RKResearch.Certified.MixedResidue.AAFour
end
