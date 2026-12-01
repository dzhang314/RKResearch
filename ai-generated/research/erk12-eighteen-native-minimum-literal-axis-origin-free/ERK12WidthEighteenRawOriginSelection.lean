module
public import ERK12WidthEighteenLegendreSixModel
public import ERK12WidthEighteenRawRankGeneral

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A strictly positive raw numerical-to-pure sextic debit selects
an original numerical column with unit physical origin. Its model
is the actual shifted Legendre six, not an auxiliary scalar variable.
No visibility, alignment, or pure rank hypothesis is used. -/
theorem actual_raw_six_unit_origin_of_rank_debit
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (debit : WidthGhostRank A b 6 <
      finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))) :
    ∃ v : Fin 18→K, v∈ghostSpace b ∧ v∈treeSpace A 6 ∧ v 0=1 ∧
      v-evalNodes A (minimumLegendreSix K)∈zeroSpace A 6 := by
  let Z : Submodule K (Fin 18→K) := ghostSpace b⊓treeSpace A 6
  have nonzero : ∃ u∈Z,u 0≠0 := by
    by_contra none
    have cut : Z≤zeroSpace A 6⊓ghostSpace b := by
      intro v hv
      obtain ⟨raw,paid⟩ := Submodule.mem_inf.mp hv
      have origin : v 0=0 := by
        by_contra no
        exact none ⟨v,hv,no⟩
      exact Submodule.mem_inf.mpr ⟨actual_raw_anchored_E6_is_pure strict ho raw origin paid,raw⟩
    have le := Submodule.finrank_mono cut
    change finrank K Z≤WidthGhostRank A b 6 at le
    exact (not_le_of_gt debit) le
  obtain ⟨u,hu,un⟩ := nonzero
  let v := (u 0)⁻¹ • u
  have vIn : v∈Z := Z.smul_mem _ hu
  obtain ⟨raw,paid⟩ := Submodule.mem_inf.mp vIn
  have origin : v 0=1 := by
    simpa only [v,Pi.smul_apply,smul_eq_mul] using inv_mul_cancel₀ un
  exact ⟨v,raw,paid,origin,actual_raw_origin_legendre_six_model strict ho raw paid origin⟩

#print axioms actual_raw_six_unit_origin_of_rank_debit

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
