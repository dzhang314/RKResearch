module

public import RKCert.ReviewedNative.SDIRK8FiveFlagClockFrame

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.FiveFlag
open GradedPathHeight ShiftedWords ShiftedWords.Ranged CenteredRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

abbrev levelClock (F : Frame A b g) (i : Fin 9) := nodes A (F.spine.node i)

theorem marks3 (F : Frame A b g) (z : Flags F 3) :
    phi (front g F.leftShift) false (levelClock F 4) (levelClock F 6) (levelClock F 7)=0 ∧
    phi (front g F.rightShift) true (1-levelClock F 5) (1-levelClock F 2) (1-levelClock F 1)=0 := by
  constructor
  · exact (z 5 (by decide) [4] [6,7] (by decide) (by decide)).1 (by decide)
  · have h:=(z 4 (by decide) [1,2] [5] (by decide) (by decide)).2 (by decide)
    rw [phi_rear]
    apply neg_eq_zero.mpr
    let R:=rear g F.rightShift
    change R [none,none,none,none,none]*R [none,(some (1-(1-levelClock F 1))),(some (1-(1-levelClock F 2))),none,(some (1-(1-levelClock F 5)))]-
      R [none,none,none,none,(some (1-(1-levelClock F 5)))]*R [none,(some (1-(1-levelClock F 1))),(some (1-(1-levelClock F 2))),none,none]=0
    simp only [sub_sub_cancel]
    rw [mul_comm (R [none,none,none,none,(some (levelClock F 5))])]
    exact h

theorem marks5 (F : Frame A b g) (z : Flags F 5) :
    phi (front g F.leftShift) true (levelClock F 3) (levelClock F 6) (levelClock F 7)=0 ∧
    phi (front g F.rightShift) false (1-levelClock F 4) (1-levelClock F 2) (1-levelClock F 1)=0 := by
  constructor
  · exact (z 4 (by decide) [3] [6,7] (by decide) (by decide)).1 (by decide)
  · have h:=(z 3 (by decide) [1,2] [4] (by decide) (by decide)).2 (by decide)
    rw [phi_rear]
    apply neg_eq_zero.mpr
    let R:=rear g F.rightShift
    change R [none,none,none,none,none]*R [none,(some (1-(1-levelClock F 1))),(some (1-(1-levelClock F 2))),(some (1-(1-levelClock F 4))),none]-
      R [none,none,none,(some (1-(1-levelClock F 4))),none]*R [none,(some (1-(1-levelClock F 1))),(some (1-(1-levelClock F 2))),none,none]=0
    simp only [sub_sub_cancel]
    rw [mul_comm (R [none,none,none,(some (levelClock F 4)),none])]
    exact h

end RKResearch.Certified.Graded.DepthEight.FiveFlag
