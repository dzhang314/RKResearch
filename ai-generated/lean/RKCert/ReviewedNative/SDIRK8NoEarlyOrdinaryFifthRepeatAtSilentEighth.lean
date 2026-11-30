module

public import Init

/-! Actual prior-clock fifth ruled out at a silent eighth: complete fourth fields and physical signed square gates. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8NoEarlyOrdinaryFifthRepeatAtSilentEighth
set_option maxRecDepth 50000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^32)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 14 ∧ h.length ≤ 14 ∧ u.length ≤ 14 ∧ v.length ≤ 14 ∧ a.length ≤ 28) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^32)) && decide (28*(p-1)^2 < 2^32) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
def arithmeticCopyFourth1031f : List Nat := [792, 709, 1]
def arithmeticCopyFourth1031h : List Nat := [157, 300]
def arithmeticCopyFourth1031u : List Nat := [873]
def arithmeticCopyFourth1031v : List Nat := [252, 626]
def arithmeticCopyFourth1031a : List Nat := [709, 769, 183]
theorem arithmeticCopyFourth1031 : gate 1031 arithmeticCopyFourth1031f arithmeticCopyFourth1031h arithmeticCopyFourth1031u arithmeticCopyFourth1031v arithmeticCopyFourth1031a = true := by decide
def arithmeticCopyFourth1783f : List Nat := [332, 1290, 1]
def arithmeticCopyFourth1783h : List Nat := [381, 572]
def arithmeticCopyFourth1783u : List Nat := [368]
def arithmeticCopyFourth1783v : List Nat := [1701, 735]
def arithmeticCopyFourth1783a : List Nat := [432, 969, 236]
theorem arithmeticCopyFourth1783 : gate 1783 arithmeticCopyFourth1783f arithmeticCopyFourth1783h arithmeticCopyFourth1783u arithmeticCopyFourth1783v arithmeticCopyFourth1783a = true := by decide
def arithmeticCopySecond1031f : List Nat := [524, 1014, 382, 1]
def arithmeticCopySecond1031h : List Nat := [481, 485, 654]
def arithmeticCopySecond1031u : List Nat := [795, 131]
def arithmeticCopySecond1031v : List Nat := [928, 658, 1004]
def arithmeticCopySecond1031a : List Nat := [837, 1592, 1790, 939, 637]
theorem arithmeticCopySecond1031 : gate 1031 arithmeticCopySecond1031f arithmeticCopySecond1031h arithmeticCopySecond1031u arithmeticCopySecond1031v arithmeticCopySecond1031a = true := by decide
def arithmeticCopySecond1783f : List Nat := [1665, 236, 1303, 1]
def arithmeticCopySecond1783h : List Nat := [1306, 352, 732]
def arithmeticCopySecond1783u : List Nat := [820, 1767]
def arithmeticCopySecond1783v : List Nat := [1083, 1164, 1101]
def arithmeticCopySecond1783a : List Nat := [1559, 2825, 2314, 1987, 453]
theorem arithmeticCopySecond1783 : gate 1783 arithmeticCopySecond1783f arithmeticCopySecond1783h arithmeticCopySecond1783u arithmeticCopySecond1783v arithmeticCopySecond1783a = true := by decide
def arithmeticCopyThird1031f : List Nat := [681, 333, 854, 1]
def arithmeticCopyThird1031h : List Nat := [900, 982, 24]
def arithmeticCopyThird1031u : List Nat := [315, 213]
def arithmeticCopyThird1031v : List Nat := [213, 514, 120]
def arithmeticCopyThird1031a : List Nat := [394, 894, 929, 303, 3]
theorem arithmeticCopyThird1031 : gate 1031 arithmeticCopyThird1031f arithmeticCopyThird1031h arithmeticCopyThird1031u arithmeticCopyThird1031v arithmeticCopyThird1031a = true := by decide
def arithmeticCopyThird1783f : List Nat := [509, 1510, 1144, 1]
def arithmeticCopyThird1783h : List Nat := [903, 1286, 1457]
def arithmeticCopyThird1783u : List Nat := [1262, 1154]
def arithmeticCopyThird1783v : List Nat := [1664, 949, 813]
def arithmeticCopyThird1783a : List Nat := [1203, 3079, 4243, 2103, 665]
theorem arithmeticCopyThird1783 : gate 1783 arithmeticCopyThird1783f arithmeticCopyThird1783h arithmeticCopyThird1783u arithmeticCopyThird1783v arithmeticCopyThird1783a = true := by decide
def starCopyFourth1031f : List Nat := [1030, 1]
def starCopyFourth1031h : List Nat := [777]
def starCopyFourth1031u : List Nat := []
def starCopyFourth1031v : List Nat := [69]
def starCopyFourth1031a : List Nat := [52]
theorem starCopyFourth1031 : gate 1031 starCopyFourth1031f starCopyFourth1031h starCopyFourth1031u starCopyFourth1031v starCopyFourth1031a = true := by decide
def starCopyFourth1783f : List Nat := [1782, 1]
def starCopyFourth1783h : List Nat := [323]
def starCopyFourth1783u : List Nat := []
def starCopyFourth1783v : List Nat := [1645]
def starCopyFourth1783a : List Nat := [298]
theorem starCopyFourth1783 : gate 1783 starCopyFourth1783f starCopyFourth1783h starCopyFourth1783u starCopyFourth1783v starCopyFourth1783a = true := by decide
def starCopySecond1031f : List Nat := [1001, 1]
def starCopySecond1031h : List Nat := [842]
def starCopySecond1031u : List Nat := []
def starCopySecond1031v : List Nat := [60]
def starCopySecond1031a : List Nat := [49]
theorem starCopySecond1031 : gate 1031 starCopySecond1031f starCopySecond1031h starCopySecond1031u starCopySecond1031v starCopySecond1031a = true := by decide
def starCopySecond1783f : List Nat := [1676, 1]
def starCopySecond1783h : List Nat := [779]
def starCopySecond1783u : List Nat := []
def starCopySecond1783v : List Nat := [943]
def starCopySecond1783a : List Nat := [412]
theorem starCopySecond1783 : gate 1783 starCopySecond1783f starCopySecond1783h starCopySecond1783u starCopySecond1783v starCopySecond1783a = true := by decide
def starCopyThird1031f : List Nat := [714, 1]
def starCopyThird1031h : List Nat := [429]
def starCopyThird1031u : List Nat := []
def starCopyThird1031v : List Nat := [882]
def starCopyThird1031a : List Nat := [367]
theorem starCopyThird1031 : gate 1031 starCopyThird1031f starCopyThird1031h starCopyThird1031u starCopyThird1031v starCopyThird1031a = true := by decide
def starCopyThird1783f : List Nat := [698, 1]
def starCopyThird1783h : List Nat := [1194]
def starCopyThird1783u : List Nat := []
def starCopyThird1783v : List Nat := [1226]
def starCopyThird1783a : List Nat := [821]
theorem starCopyThird1783 : gate 1783 starCopyThird1783f starCopyThird1783h starCopyThird1783u starCopyThird1783v starCopyThird1783a = true := by decide
end RKCert.Portable.SDIRK8NoEarlyOrdinaryFifthRepeatAtSilentEighth
end
