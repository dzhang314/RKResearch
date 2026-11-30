module
public import SDIRKSevenAALeaderActual
public import SDIRKSevenAALeaderCompiled
public import SDIRKSevenAAPrimaryCoeffCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K]

/-- Optional compiled version, with only the explicit primary identity
and the rank-54 finite products supplied by compiler leaves. -/
theorem actual_guarded_AA_leader_ne
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : aaQLeader γ⁻¹≠0 :=
  actual_guarded_AA_leader_ne_of_literal_replays primaryCoeffCompiled leaderCompiledReceipt
    ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2

#print axioms actual_guarded_AA_leader_ne

end RKResearch.Certified.MixedResidue.AAFour
end
