module

public import Init

/-! The two terminal weights are active, the three initial weights inactive.
Masks here encode only physical stages 4 through 8; none is an aggregate
clock weight. These theorems join seven externally proved physical cuts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SingleDirtyFirstCubicDetected

def admissible (mask : Nat) : Bool :=
  ((List.range 5).filter (fun j => mask.testBit j)).length == 3 &&
    !(mask.testBit 0 && mask.testBit 1)

theorem fiveActiveMasks :
    (List.range 32).filter admissible = [13, 14, 21, 22, 25, 26, 28] := by decide

theorem noUndetectedFive {m : Nat} (hm : m ∈ (List.range 32).filter admissible)
    (silentFiveEight : m ≠ 13) (silentFourEight : m ≠ 14)
    (ordinaryFourSixEight : m ≠ 21) (ordinaryFiveSixEight : m ≠ 22)
    (ordinaryFourSevenEight : m ≠ 25) (ordinaryFiveSevenEight : m ≠ 26)
    (lastFive : m ≠ 28) : False := by
  rw [fiveActiveMasks] at hm
  simp_all

end RKCert.Portable.SDIRK8SingleDirtyFirstCubicDetected
end
