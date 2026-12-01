module
public import Init

@[expose] public section

namespace ERK12.FiveHeadSolitary

theorem clearedPairDeterminant (t : Int) :
    (-4) * (-4*(t+1)) - 3*t*4 = 4*(t+4) := by
  omega

theorem actualGrades : 3 + 1 + 1 = 5 ∧ 2 + 5 = 7 ∧ 2 + 6 ≤ 11 := by
  decide

end ERK12.FiveHeadSolitary
