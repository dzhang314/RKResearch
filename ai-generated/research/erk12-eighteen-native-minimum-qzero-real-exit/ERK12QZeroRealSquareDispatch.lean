module
public import ERK12QZeroNoEarlySquareExit
public import ERK12QZeroEarlySquareExit
public import ERK12QZeroFineRealBoxes
public import ERK12QZeroSquareAllPairs

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open Polynomial WidthEighteen CardinalPair
noncomputable section

def extendedGrid (z : Fin 5→ℝ) (i : Nat) : ℝ :=
  if h : i < 5 then z ⟨i,h⟩ else 0

theorem extended_grid_at (z : Fin 5→ℝ) (i : Fin 5) : extendedGrid z i.val=z i := by
  rw [extendedGrid,dite_eq_left i.isLt]

theorem extended_grid_bounding (z : Fin 5→ℝ) (bound : ∀ i,RealHolds (fineBox i.val) (z i))
    (k : Nat) : RealHolds (fineBox k) (extendedGrid z k) := by
  by_cases h : k < 5
  · exact (extended_grid_at z ⟨k,h⟩).symm ▸ bound ⟨k,h⟩
  · have e : k=(k-5)+5 := by omega
    have outside : fineBox k=Interval.ofInt 0 := by rw [e]; rfl
    rw [outside,extendedGrid,dite_eq_right h]
    simpa only [Int.cast_zero] using real_holds_int 0

/-- Exact ordered-root specialization of both verified portable rank
banks; no physical abscissa at either completion is presumed ordered. -/
theorem real_qzero_scalar_chart_false {a b : ℝ} {P L : ℝ[X]}
    (actual : MinimumQZeroScalarIngress a b P L) : False := by
  obtain ⟨z,_,bound,grid⟩ := fine_real_lobatto_grid
  obtain ⟨i,rfl⟩ := (grid a).mp actual.firstRoot
  obtain ⟨j,rfl⟩ := (grid b).mp actual.nextRoot
  let Z := extendedGrid z
  have ne : i≠j := fun e=>actual.separate (congrArg z e)
  have meaning (k : Nat) (h : k < 5) : originalLobattoClockD (Z k)=0 := by
    rw [show Z k=z ⟨k,h⟩ from extended_grid_at z ⟨k,h⟩]
    exact (grid _).mpr ⟨⟨k,h⟩,rfl⟩
  have read (early : Bool) := scaled_box_rank_nonzero early (extended_grid_bounding z bound)
    i.val j.val (all_square_box_pairs early i j ne)
  have paid : MinimumQZeroScalarIngress (Z i.val) (Z j.val) P L := by
    change MinimumQZeroScalarIngress (extendedGrid z i.val) (extendedGrid z j.val) P L
    rwa [extended_grid_at z i,extended_grid_at z j]
  rcases paid.actualAlternative with early|ordinary
  · exact early_numeric_zero_rank_false Z i.val j.val meaning (read true).1 (read true).2 paid early
  · exact no_early_numeric_zero_rank_false Z i.val j.val meaning (read false).1 (read false).2 paid ordinary

#print axioms real_qzero_scalar_chart_false

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
