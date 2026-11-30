module
public import ERK12WidthEighteenReverseBand
public import RKCert.ReviewedNative.PhysicalRestrictionDual

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Every finite collection of original coordinates sharing one
numeric clock has full local E6 read rank. This is a local statement
about that fibre's actual coordinates, not a global prefix-surjectivity
premise or any theorem about already-moved stages. -/
theorem actual_sharp_fibre_E6_restriction_full
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (T : Finset (Fin 18)) {a : K} (same : ∀ i∈T,reflectedClock A i=a) :
    (treeSpace A 6).map (restrictStageColumns T)=⊤ := by
  let E := treeSpace A 6
  let X := E.map (restrictStageColumns T)
  have dual : annih X=⊥ := by
    apply bot_unique
    intro w hw
    rw [Submodule.mem_bot]
    have orig : extendStageRows T w ∈ annih E := by
      apply mem_annih.mpr
      intro v hv
      rw [row_extendStageRows]
      exact mem_annih.mp hw _ (Submodule.mem_map_of_mem hv)
    have outside (i : Fin 18) (off : reflectedClock A i≠a) : extendStageRows T w i=0 :=
      extendStageRows_off T w (fun there=>off (same i there))
    have z := actual_sharp_no_one_clock_annihilator strict ho f6 orig outside
    apply extendStageRows_injective T
    rwa [map_zero]
  change X=⊤
  rw [←annih_annih X,dual]
  apply top_unique
  intro u _
  apply mem_annih.mpr
  intro v hv
  rw [Submodule.mem_bot] at hv
  rw [hv]
  simp [row_apply,dotProduct]

#print axioms actual_sharp_fibre_E6_restriction_full

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
