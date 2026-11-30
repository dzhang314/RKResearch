module

public import Init

/-! Complete original-weight noncubic fifth-pivot and quadratic head-interpolant height witnesses. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticNoncubicStarFifthPivots
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (1<f.length ∧ f.length≤16 ∧ h.length<f.length ∧ u.length<f.length ∧ v.length<f.length ∧ a.length≤32) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (32*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
def primary0Fifthf : List Nat := [387, 635, 163, 173, 689, 1]
def primary0Fifthh : List Nat := [586, 596, 285, 919, 769]
def primary0Fifthu : List Nat := [143, 435, 332, 512]
def primary0Fifthv : List Nat := [209, 719, 359, 97, 754]
def primary0Fiftha : List Nat := [182, 824, 1153, 1200, 2023, 1843, 919, 1147, 594]
theorem primary0FifthEmpty : gate 977 primary0Fifthf primary0Fifthh primary0Fifthu primary0Fifthv primary0Fiftha = true := by decide
def primary0Quadraticf : List Nat := [549, 36, 1]
def primary0Quadratich : List Nat := [966, 625]
def primary0Quadraticu : List Nat := [861]
def primary0Quadraticv : List Nat := [783, 144]
def primary0Quadratica : List Nat := [1258, 675, 93]
theorem primary0QuadraticEmpty : gate 977 primary0Quadraticf primary0Quadratich primary0Quadraticu primary0Quadraticv primary0Quadratica = true := by decide
def primary1Fifthf : List Nat := [387, 635, 163, 173, 689, 1]
def primary1Fifthh : List Nat := [870, 710, 364, 809, 203]
def primary1Fifthu : List Nat := [359, 57, 28, 728]
def primary1Fifthv : List Nat := [431, 969, 756, 730, 367]
def primary1Fiftha : List Nat := [526, 1432, 1646, 2297, 2772, 1533, 1047, 969, 77]
theorem primary1FifthEmpty : gate 977 primary1Fifthf primary1Fifthh primary1Fifthu primary1Fifthv primary1Fiftha = true := by decide
def primary1Quadraticf : List Nat := [549, 36, 1]
def primary1Quadratich : List Nat := [0, 294]
def primary1Quadraticu : List Nat := [541]
def primary1Quadraticv : List Nat := [831, 593]
def primary1Quadratica : List Nat := [304, 270, 179]
theorem primary1QuadraticEmpty : gate 977 primary1Quadraticf primary1Quadratich primary1Quadraticu primary1Quadraticv primary1Quadratica = true := by decide
def primary2Fifthf : List Nat := [387, 635, 163, 173, 689, 1]
def primary2Fifthh : List Nat := [2, 675, 465, 361, 835]
def primary2Fifthu : List Nat := [422, 804, 452, 154]
def primary2Fifthv : List Nat := [900, 707, 89, 893, 868]
def primary2Fiftha : List Nat := [169, 1216, 1689, 1296, 2307, 2335, 1166, 1193, 742]
theorem primary2FifthEmpty : gate 977 primary2Fifthf primary2Fifthh primary2Fifthu primary2Fifthv primary2Fiftha = true := by decide
def primary2Quadraticf : List Nat := [549, 36, 1]
def primary2Quadratich : List Nat := [445, 717]
def primary2Quadraticu : List Nat := [195]
def primary2Quadraticv : List Nat := [653, 245]
def primary2Quadratica : List Nat := [407, 598, 180]
theorem primary2QuadraticEmpty : gate 977 primary2Quadraticf primary2Quadratich primary2Quadraticu primary2Quadraticv primary2Quadratica = true := by decide
def control0Fifthf : List Nat := [1861, 1611, 1510, 2529, 703, 1]
def control0Fifthh : List Nat := [1598, 1148, 799, 1603, 1393]
def control0Fifthu : List Nat := [2311, 892, 321, 14]
def control0Fifthv : List Nat := [627, 2212, 731, 64, 831]
def control0Fiftha : List Nat := [1956, 3555, 3590, 4223, 3981, 2479, 755, 528, 427]
theorem control0FifthEmpty : gate 2711 control0Fifthf control0Fifthh control0Fifthu control0Fifthv control0Fiftha = true := by decide
def control0Quadraticf : List Nat := [2580, 726, 1]
def control0Quadratich : List Nat := [414, 635]
def control0Quadraticu : List Nat := [185]
def control0Quadraticv : List Nat := [2154, 1558]
def control0Quadratica : List Nat := [505, 792, 365]
theorem control0QuadraticEmpty : gate 2711 control0Quadraticf control0Quadratich control0Quadraticu control0Quadraticv control0Quadratica = true := by decide
def control1Fifthf : List Nat := [1861, 1611, 1510, 2529, 703, 1]
def control1Fifthh : List Nat := [380, 1568, 682, 2606, 1155]
def control1Fifthu : List Nat := [2092, 1451, 1154, 2278]
def control1Fifthv : List Nat := [1890, 1146, 2105, 215, 897]
def control1Fiftha : List Nat := [1701, 3493, 4253, 8362, 6579, 5807, 3754, 1545, 383]
theorem control1FifthEmpty : gate 2711 control1Fifthf control1Fifthh control1Fifthu control1Fifthv control1Fiftha = true := by decide
def control1Quadraticf : List Nat := [2580, 726, 1]
def control1Quadratich : List Nat := [1950, 719]
def control1Quadraticu : List Nat := [2481]
def control1Quadraticv : List Nat := [1290, 1320]
def control1Quadratica : List Nat := [3289, 1956, 351]
theorem control1QuadraticEmpty : gate 2711 control1Quadraticf control1Quadratich control1Quadraticu control1Quadraticv control1Quadratica = true := by decide
def control2Fifthf : List Nat := [1861, 1611, 1510, 2529, 703, 1]
def control2Fifthh : List Nat := [1328, 380, 2677, 337, 2709]
def control2Fifthu : List Nat := [123, 2637, 2294, 645]
def control2Fifthv : List Nat := [240, 1423, 1058, 2295, 1678]
def control2Fiftha : List Nat := [202, 2614, 4165, 6097, 6758, 7238, 4197, 2670, 1677]
theorem control2FifthEmpty : gate 2711 control2Fifthf control2Fifthh control2Fifthu control2Fifthv control2Fiftha = true := by decide
def control2Quadraticf : List Nat := [2580, 726, 1]
def control2Quadratich : List Nat := [168, 1540]
def control2Quadraticu : List Nat := [1405]
def control2Quadraticv : List Nat := [321, 2314]
def control2Quadratica : List Nat := [1357, 702, 1315]
theorem control2QuadraticEmpty : gate 2711 control2Quadraticf control2Quadratich control2Quadraticu control2Quadraticv control2Quadratica = true := by decide
end RKCert.Portable.SDIRK8GenuineMixedQuinticNoncubicStarFifthPivots
end
