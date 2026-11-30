module

public import Init

/-! Whole lost fifth-slope star field for a genuine quintic, without any shared-root assumption. -/
public section
namespace RKCert.Portable.SDIRK8MixedQuinticLostFifthSlopesWeightIndependentEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (n p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=n+1 ∧ h.length≤n ∧ u.length≤n ∧ v.length≤n ∧ a.length≤2*n+1) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (2*(n+1)*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
def starMinusMainf : List Nat := [265, 664, 81, 370, 405, 581, 147, 770, 679, 328, 344, 512, 1]
def starMinusMainh : List Nat := [1030, 464, 751, 823, 423, 709, 144, 227, 746, 128, 214, 914]
def starMinusMainu : List Nat := [861, 143, 129, 241, 990, 880, 733, 110, 101, 676, 268]
def starMinusMainv : List Nat := [313, 139, 464, 183, 71, 312, 342, 947, 386, 413, 425, 672]
def starMinusMaina : List Nat := [534, 871, 947, 1208, 1540, 2590, 2183, 3622, 3474, 3906, 4545, 4909, 4132, 4176, 3516, 2980, 2684, 2113, 1907, 1328, 963, 650, 596]
theorem starMinusMainTrueLostFifthSlope : gate 12 1031 starMinusMainf starMinusMainh starMinusMainu starMinusMainv starMinusMaina = true := by decide
def starPlusMainf : List Nat := [265, 664, 81, 370, 405, 581, 147, 770, 679, 328, 344, 512, 1]
def starPlusMainh : List Nat := [817, 631, 319, 8, 660, 604, 252, 127, 388, 977, 202, 564]
def starPlusMainu : List Nat := [479, 846, 531, 85, 266, 705, 858, 616, 795, 8, 335]
def starPlusMainv : List Nat := [227, 221, 590, 1009, 42, 708, 79, 506, 999, 537, 148, 769]
def starPlusMaina : List Nat := [303, 840, 1392, 1833, 1637, 2330, 2559, 3415, 4103, 4705, 3824, 4800, 4909, 4270, 3613, 3090, 3221, 2638, 1927, 1586, 1168, 398, 421]
theorem starPlusMainTrueLostFifthSlope : gate 12 1031 starPlusMainf starPlusMainh starPlusMainu starPlusMainv starPlusMaina = true := by decide
def starMinusControlf : List Nat := [1026, 867, 264, 596, 1361, 1125, 1107, 856, 184, 1545, 83, 888, 1]
def starMinusControlh : List Nat := [1778, 1555, 1464, 1733, 1045, 1215, 1429, 931, 772, 1312, 363, 1737]
def starMinusControlu : List Nat := [228, 1691, 1126, 1756, 542, 927, 574, 1112, 1698, 1573, 292]
def starMinusControlv : List Nat := [784, 1310, 1134, 789, 978, 1071, 1031, 68, 996, 1102, 1476, 549]
def starMinusControla : List Nat := [913, 3074, 4421, 5498, 6399, 7841, 9234, 9939, 10952, 11828, 12812, 12364, 13129, 10796, 9752, 7592, 6431, 5551, 4032, 3691, 2576, 1696, 535]
theorem starMinusControlTrueLostFifthSlope : gate 12 1783 starMinusControlf starMinusControlh starMinusControlu starMinusControlv starMinusControla = true := by decide
def starPlusControlf : List Nat := [1026, 867, 264, 596, 1361, 1125, 1107, 856, 184, 1545, 83, 888, 1]
def starPlusControlh : List Nat := [5, 228, 319, 50, 738, 568, 354, 852, 1011, 471, 1420, 46]
def starPlusControlu : List Nat := [228, 1691, 1126, 1756, 542, 927, 574, 1112, 1698, 1573, 292]
def starPlusControlv : List Nat := [999, 473, 649, 994, 805, 712, 752, 1715, 787, 681, 307, 1234]
def starPlusControla : List Nat := [134, 1213, 1745, 2083, 2744, 3683, 4399, 5888, 6916, 7161, 8089, 7138, 8682, 7431, 7202, 5781, 4860, 4483, 3641, 2516, 1386, 1137, 32]
theorem starPlusControlTrueLostFifthSlope : gate 12 1783 starPlusControlf starPlusControlh starPlusControlu starPlusControlv starPlusControla = true := by decide
end RKCert.Portable.SDIRK8MixedQuinticLostFifthSlopesWeightIndependentEighth
end
