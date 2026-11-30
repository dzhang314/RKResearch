module

public import Init

/-! Source-bound quartic profile and fifth-nodal Bézout receipts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8LowReverseQuarticWeightIndependentEighth
set_option maxHeartbeats 1000000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^48)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 10 ∧ h.length ≤ 10 ∧ u.length ≤ 10 ∧ v.length ≤ 10 ∧ a.length ≤ 20) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^48)) && decide (20*(p-1)^2 < 2^48) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
def arithmeticCofactor1031f : List Nat := [930, 115, 477, 781, 961, 150, 422, 325, 1019, 1]
def arithmeticCofactor1031h : List Nat := [429, 235, 285, 396, 660, 438, 238, 1002, 179]
def arithmeticCofactor1031u : List Nat := [330, 416, 484, 291, 303, 527, 227, 381]
def arithmeticCofactor1031v : List Nat := [8, 82, 412, 573, 948, 719, 40, 743, 810]
def arithmeticCofactor1031a : List Nat := [301, 448, 828, 1117, 1828, 2334, 2234, 2908, 3347, 3382, 2959, 2978, 2321, 1428, 1261, 1293, 141]
theorem arithmeticCofactor1031 : gate 1031 arithmeticCofactor1031f arithmeticCofactor1031h arithmeticCofactor1031u arithmeticCofactor1031v arithmeticCofactor1031a = true := by decide
def arithmeticCofactor1129f : List Nat := [71, 251, 340, 950, 649, 933, 369, 45, 688, 1]
def arithmeticCofactor1129h : List Nat := [410, 510, 209, 629, 144, 103, 144, 151, 585]
def arithmeticCofactor1129u : List Nat := [810, 774, 227, 371, 624, 1050, 1078, 286]
def arithmeticCofactor1129v : List Nat := [248, 868, 795, 913, 1113, 61, 45, 874, 702]
def arithmeticCofactor1129a : List Nat := [141, 656, 1157, 1978, 2786, 2892, 2807, 3087, 3799, 4001, 3390, 2786, 1771, 990, 899, 722, 364]
theorem arithmeticCofactor1129 : gate 1129 arithmeticCofactor1129f arithmeticCofactor1129h arithmeticCofactor1129u arithmeticCofactor1129v arithmeticCofactor1129a = true := by decide
def arithmeticPure1031f : List Nat := [236, 3, 252, 961, 1028]
def arithmeticPure1031h : List Nat := [249, 938, 735, 530, 166]
def arithmeticPure1031u : List Nat := [938, 935, 990, 128]
def arithmeticPure1031v : List Nat := [614, 73, 912, 52]
def arithmeticPure1031a : List Nat := [363, 793, 1183, 2345, 2883, 2404, 1280, 136]
theorem arithmeticPure1031 : gate 1031 arithmeticPure1031f arithmeticPure1031h arithmeticPure1031u arithmeticPure1031v arithmeticPure1031a = true := by decide
def arithmeticPure1129f : List Nat := [767, 1091, 599, 168, 1003]
def arithmeticPure1129h : List Nat := [848, 616, 474, 502, 1053]
def arithmeticPure1129u : List Nat := [782, 479, 124, 217]
def arithmeticPure1129v : List Nat := [668, 167, 1051, 383]
def arithmeticPure1129a : List Nat := [1033, 1571, 2123, 1866, 2389, 1343, 1293, 550]
theorem arithmeticPure1129 : gate 1129 arithmeticPure1129f arithmeticPure1129h arithmeticPure1129u arithmeticPure1129v arithmeticPure1129a = true := by decide
def starCofactor1031f : List Nat := [576, 241, 434, 797, 298, 769, 169, 524, 124, 1]
def starCofactor1031h : List Nat := [563, 644, 586, 951, 140, 524, 641, 118, 626]
def starCofactor1031u : List Nat := [154, 523, 111, 790, 270, 501, 308, 893]
def starCofactor1031v : List Nat := [531, 947, 34, 471, 419, 246, 862, 593, 771]
def starCofactor1031a : List Nat := [376, 1177, 1161, 2113, 2319, 2121, 3574, 3585, 3952, 3941, 3175, 2519, 2229, 1372, 1562, 556, 469]
theorem starCofactor1031 : gate 1031 starCofactor1031f starCofactor1031h starCofactor1031u starCofactor1031v starCofactor1031a = true := by decide
def starCofactor1129f : List Nat := [121, 167, 686, 707, 667, 849, 111, 539, 177, 1]
def starCofactor1129h : List Nat := [615, 327, 638, 942, 611, 269, 617, 1111, 263]
def starCofactor1129u : List Nat := [1046, 138, 128, 120, 529, 32, 645, 792]
def starCofactor1129v : List Nat := [143, 281, 986, 998, 85, 642, 714, 784, 525]
def starCofactor1129a : List Nat := [190, 364, 1369, 1878, 2061, 3050, 2887, 3348, 3759, 4537, 3779, 2927, 2270, 1797, 1704, 824, 123]
theorem starCofactor1129 : gate 1129 starCofactor1129f starCofactor1129h starCofactor1129u starCofactor1129v starCofactor1129a = true := by decide
def starPure1031f : List Nat := [946, 669, 165, 261, 596]
def starPure1031h : List Nat := [249, 938, 735, 530, 166]
def starPure1031u : List Nat := [67, 364, 1015, 457]
def starPure1031v : List Nat := [56, 255, 637, 533]
def starPure1031a : List Nat := [75, 490, 1604, 2072, 1669, 1289, 1079, 350]
theorem starPure1031 : gate 1031 starPure1031f starPure1031h starPure1031u starPure1031v starPure1031a = true := by decide
def starPure1129f : List Nat := [812, 695, 519, 965, 1026]
def starPure1129h : List Nat := [848, 616, 474, 502, 1053]
def starPure1129u : List Nat := [272, 1108, 950, 445]
def starPure1129v : List Nat := [111, 542, 726, 927]
def starPure1129a : List Nat := [279, 1432, 2378, 3016, 3060, 3241, 2333, 1269]
theorem starPure1129 : gate 1129 starPure1129f starPure1129h starPure1129u starPure1129v starPure1129a = true := by decide
end RKCert.Portable.SDIRK8LowReverseQuarticWeightIndependentEighth
end
