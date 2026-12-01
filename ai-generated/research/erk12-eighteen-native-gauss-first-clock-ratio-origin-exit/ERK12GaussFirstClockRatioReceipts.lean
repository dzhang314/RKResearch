module
public import ERK12WidthEighteenGaussOmittedIntervals

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

/-- Exact rational point/interval cover of the allowed first clock ratios;
the last two intervals enclose the quadratic roots. -/
def firstClockRatioTarget (k : Fin 5) : I :=
  if k=0 then ⟨1,1,2⟩ else
  if k=1 then ⟨3,3,7⟩ else
  if k=2 then ⟨4,4,7⟩ else
  if k=3 then ⟨311,312,1000⟩ else ⟨688,689,1000⟩

theorem first_clock_ratio_target_pos :
    ∀ k : Fin 5,0<(firstClockRatioTarget k).den ∧
      0<(firstClockRatioTarget k).lo ∧ 0<(firstClockRatioTarget k).hi := by
  decide

/-- All original Gaussian box ratios avoid all five target intervals,
checked by exact integer cross multiplication. -/
theorem first_clock_gauss_ratio_receipts :
    ∀ i j : Fin 6, ∀ k : Fin 5,
    let p := root i.val
    let q := root j.val
    let a := firstClockRatioTarget k
    q.hi*a.den < a.lo*p.lo ∨ a.hi*p.hi < q.lo*a.den := by
  decide

#print axioms first_clock_ratio_target_pos
#print axioms first_clock_gauss_ratio_receipts

end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
end
