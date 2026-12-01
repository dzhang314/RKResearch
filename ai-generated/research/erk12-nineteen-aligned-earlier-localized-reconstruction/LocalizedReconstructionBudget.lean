module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.LocalizedReconstructionBudget

theorem fourRemain (h lost : Nat) (hh : 5≤h) (hl : lost≤1) :
    4≤h-lost := by omega

theorem actualAdvanceGrade (d : Nat) (paid : d≤3) :
    d+2≤5 := by omega

theorem lowCorrectionFits (d : Nat) (h : 1≤d) :
    1≤d := h

theorem causalInsertion {rep donor target : Nat}
    (before : rep ≤ donor) (strict : donor < target) :
    rep < target :=
  Nat.lt_of_le_of_lt before strict

theorem unearnedRoot (grade degree roots : Nat)
    (degreeCap : degree≤grade-1) (rootCount : roots≥grade)
    (gradePos : grade≥1) :
    roots>degree := by omega

end RKCert.Research.ERK12.LocalizedReconstructionBudget
