module
public import ERK12WidthEighteenSharpNumericalBase

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The true numerical sextic is exactly one dimension beyond
the paid base. A row already annihilating the base needs only
this one actual extra pairing to belong to the full E6 annihilator. -/
theorem actual_sharp_numerical_complement
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    ∃ η ∈ treeSpace A 6,
      ∀ q ∈ annih (sharpNumericalBase A),row q η=0 → q ∈ annih (treeSpace A 6) := by
  let E := sharpNumericalBase A
  let T := treeSpace A 6
  obtain ⟨sub,small,_⟩ := actual_sharp_numerical_base_exact strict ho f6
  have tRank : finrank K T=14 := by
    change WidthTreeRank A 6=14
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have eRank : finrank K E=13 := small
  have complement : ∃ η ∈ T,η ∉ E := by
    by_contra no
    have sub' : T ≤ E := fun _ paid=>by
      by_contra away
      exact no ⟨_,paid,away⟩
    have cap := Submodule.finrank_mono sub'
    rw [tRank,eRank] at cap
    omega
  obtain ⟨η,ηT,ηE⟩ := complement
  have full : E ⊔ K∙η=T := Submodule.eq_of_le_of_finrank_le
    (sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr ηT)) (by
      rw [Submodule.finrank_sup_span_singleton ηE,eRank,tRank])
  refine ⟨η,ηT,fun q qE pair=>mem_annih.mpr (fun u uT=>?_ )⟩
  change u ∈ T at uT
  rw [←full] at uT
  obtain ⟨p,pE,s,sE,rfl⟩ := Submodule.mem_sup.mp uT
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp sE
  rw [map_add,map_smul,mem_annih.mp qE _ pE,pair,smul_zero,add_zero]

#print axioms actual_sharp_numerical_complement
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
