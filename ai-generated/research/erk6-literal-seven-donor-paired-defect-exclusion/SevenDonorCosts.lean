module
public import Init

@[expose] public section

namespace ERK6.LiteralSevenDonorPair

theorem gradePayments :
    3 + 2 = 5 ∧ 4 + 1 = 5 ∧ 2 + 3 = 5 := by decide

-- Both integrations are cleared by 60.
theorem fixedQuadraticMoment0 : (3 : Int) - 5 + 2 = 0 := by decide

theorem fixedQuadraticMoment1 :
    ((12 : Int) - 10) - (15 - 12) + (4 - 3) = 0 := by decide

theorem constantConflict : (2 : Int) * 5 ≠ 9 := by decide

end ERK6.LiteralSevenDonorPair
