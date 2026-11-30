module

public import Init

/-! Source-bound five-active sixth-stage determinant at the actual silent fifth and eighth. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8UndetectedFiveOrdinaryFourthSilentEighth
set_option maxHeartbeats 1000000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^48)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 10 ∧ h.length ≤ 10 ∧ u.length ≤ 10 ∧ v.length ≤ 10 ∧ a.length ≤ 20) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^48)) && decide (20*(p-1)^2 < 2^48) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
def arithmeticTrueFifthAndSixth1031f : List Nat := [624, 289, 56, 1]
def arithmeticTrueFifthAndSixth1031h : List Nat := [234, 889, 1017]
def arithmeticTrueFifthAndSixth1031u : List Nat := [456, 578]
def arithmeticTrueFifthAndSixth1031v : List Nat := [401, 474, 925]
def arithmeticTrueFifthAndSixth1031a : List Nat := [367, 931, 1201, 1297, 913]
theorem arithmeticTrueFifthAndSixth1031 : gate 1031 arithmeticTrueFifthAndSixth1031f arithmeticTrueFifthAndSixth1031h arithmeticTrueFifthAndSixth1031u arithmeticTrueFifthAndSixth1031v arithmeticTrueFifthAndSixth1031a = true := by decide
def arithmeticTrueFifthAndSixth1129f : List Nat := [476, 935, 985, 1]
def arithmeticTrueFifthAndSixth1129h : List Nat := [670, 734, 167]
def arithmeticTrueFifthAndSixth1129u : List Nat := [192, 670]
def arithmeticTrueFifthAndSixth1129v : List Nat := [755, 906, 165]
def arithmeticTrueFifthAndSixth1129a : List Nat := [529, 1470, 1521, 826, 25]
theorem arithmeticTrueFifthAndSixth1129 : gate 1129 arithmeticTrueFifthAndSixth1129f arithmeticTrueFifthAndSixth1129h arithmeticTrueFifthAndSixth1129u arithmeticTrueFifthAndSixth1129v arithmeticTrueFifthAndSixth1129a = true := by decide
def starTrueFifthAndSixth1031f : List Nat := [1025, 18, 1022, 1]
def starTrueFifthAndSixth1031h : List Nat := [106, 925, 705]
def starTrueFifthAndSixth1031u : List Nat := [344, 945]
def starTrueFifthAndSixth1031v : List Nat := [321, 141, 569]
def starTrueFifthAndSixth1031a : List Nat := [375, 1248, 762, 1544, 390]
theorem starTrueFifthAndSixth1031 : gate 1031 starTrueFifthAndSixth1031f starTrueFifthAndSixth1031h starTrueFifthAndSixth1031u starTrueFifthAndSixth1031v starTrueFifthAndSixth1031a = true := by decide
def starTrueFifthAndSixth1129f : List Nat := [1123, 18, 1120, 1]
def starTrueFifthAndSixth1129h : List Nat := [662, 1112, 273]
def starTrueFifthAndSixth1129u : List Nat := [544, 247]
def starTrueFifthAndSixth1129v : List Nat := [873, 397, 698]
def starTrueFifthAndSixth1129a : List Nat := [1053, 1347, 1555, 1029, 169]
theorem starTrueFifthAndSixth1129 : gate 1129 starTrueFifthAndSixth1129f starTrueFifthAndSixth1129h starTrueFifthAndSixth1129u starTrueFifthAndSixth1129v starTrueFifthAndSixth1129a = true := by decide
end RKCert.Portable.SDIRK8UndetectedFiveOrdinaryFourthSilentEighth
end
