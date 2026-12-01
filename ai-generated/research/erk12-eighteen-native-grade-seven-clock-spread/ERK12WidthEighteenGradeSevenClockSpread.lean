module
public import ERK12WidthEighteenReverseBand

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The first true successor tree grade in the sharp rank-six chart
is exactly the original clock spread. The reverse grade-three band is
admissible at grade seven and has rank three. No reduced order is used. -/
theorem actual_sharp_grade_seven_clock_spread
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) :
    WidthTreeRank A 7=15 ∧
      treeSpace A 7=treeSpace A 6 ⊔ (treeSpace A 6).map (diag (nodes A)) := by
  let E := treeSpace A 6
  let S := E ⊔ E.map (diag (nodes A))
  have es : E ≤ S := le_sup_left
  have se : S ≤ treeSpace A 7 :=
    sup_le (treeSpace_mono A (by decide))
      (Submodule.map_le_iff_le_comap.mpr (diag_treeSpace A 6))
  have strictGain : E < S := by
    refine lt_of_le_of_ne es (fun eq=>?_ )
    apply actual_great_six_annihilator_escape strict ho f6
    apply annih_map_diag
    exact Submodule.map_le_iff_le_comap.mp
      ((show E.map (diag (nodes A)) ≤ S from le_sup_right).trans eq.ge)
  have eRank : finrank K E=14 := by
    change WidthTreeRank A 6=14
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have sr := Submodule.finrank_lt_finrank_of_lt strictGain
  rw [eRank] at sr
  have band := back_annih ho 7 3 (by decide)
  obtain ⟨_,_,_,_,_,ranks,_⟩ := exists_actual_great_six_terminal strict ho f6
  have debt := Submodule.finrank_mono band
  rw [ranks 3 (by decide)] at debt
  have cap := finrank_annih (treeSpace A 7)
  rw [Fintype.card_fin] at cap
  have cmp := Submodule.finrank_mono se
  have ex : finrank K (treeSpace A 7)=15 := by omega
  exact ⟨ex,(Submodule.eq_of_le_of_finrank_le se (by omega)).symm⟩

#print axioms actual_sharp_grade_seven_clock_spread
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
