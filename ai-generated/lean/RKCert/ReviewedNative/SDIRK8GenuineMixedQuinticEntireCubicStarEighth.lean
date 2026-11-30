module

public import Init

/-! Original-weight terminal and ordinary mass projections for the complete cubic-star fifth chart. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticEntireCubicStarEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (1<f.length ∧ f.length≤128 ∧ h.length<f.length ∧ u.length<f.length ∧ v.length<f.length ∧ a.length≤256) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (256*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
def primary0f : List Nat := [2855, 1900, 1994, 1974, 1581, 289, 4267, 2356, 961, 202, 3171, 1]
def primary0h : List Nat := [4785, 2006, 1950, 2975, 1976, 2486, 276, 1090, 3180, 3101, 1852]
def primary0u : List Nat := [781, 2088, 3930, 1410, 611, 4116, 4159, 1148, 3073, 540]
def primary0v : List Nat := [2193, 549, 553, 752, 4242, 4766, 3406, 4605, 2704, 4394, 4643]
def primary0a : List Nat := [2533, 2881, 4931, 5873, 9251, 13532, 14588, 18095, 22329, 23270, 21478, 18413, 21687, 17698, 16339, 14787, 10533, 8109, 8611, 4828, 1712]
theorem primary0CubicStarEmpty : gate 5023 primary0f primary0h primary0u primary0v primary0a = true := by decide
def primary1f : List Nat := [2855, 1900, 1994, 1974, 1581, 289, 4267, 2356, 961, 202, 3171, 1]
def primary1h : List Nat := [2844, 1647, 5015, 1179, 2321, 1482, 308, 4495, 435, 1387, 1861]
def primary1u : List Nat := [3734, 2564, 3737, 711, 3474, 769, 3645, 3319, 454, 2709]
def primary1v : List Nat := [4353, 1434, 310, 1812, 3821, 792, 4191, 4578, 4655, 3275, 425]
def primary1a : List Nat := [4587, 5109, 9568, 7884, 11325, 10054, 16223, 19870, 21975, 20044, 23259, 18792, 14515, 14957, 12562, 10121, 9969, 6278, 3062, 3041, 158]
theorem primary1CubicStarEmpty : gate 5023 primary1f primary1h primary1u primary1v primary1a = true := by decide
def primary2f : List Nat := [2855, 1900, 1994, 1974, 1581, 289, 4267, 2356, 961, 202, 3171, 1]
def primary2h : List Nat := [3997, 2136, 4229, 2777, 4270, 885, 1512, 1752, 4262, 2404, 4639]
def primary2u : List Nat := [490, 1682, 2291, 1265, 1868, 4693, 925, 2223, 1278, 707]
def primary2v : List Nat := [448, 19, 3658, 1337, 4933, 602, 2854, 411, 4733, 352, 2134]
def primary2a : List Nat := [635, 1347, 5429, 5329, 11230, 11154, 15441, 13117, 19862, 13713, 19275, 17272, 21010, 11929, 14424, 9029, 8864, 5278, 7186, 1793, 1971]
theorem primary2CubicStarEmpty : gate 5023 primary2f primary2h primary2u primary2v primary2a = true := by decide
def control0f : List Nat := [5922, 5257, 1879, 9577, 8444, 6368, 6587, 9628, 12022, 14352, 12399, 2595, 5886, 11062, 7562, 1815, 13154, 8468, 10189, 1]
def control0h : List Nat := [7206, 4321, 12488, 10975, 7954, 12593, 2939, 10120, 11330, 11570, 4324, 723, 15051, 8940, 1984, 9374, 2228, 8374, 14333]
def control0u : List Nat := [16025, 9822, 14718, 9478, 13084, 6686, 5017, 9052, 6362, 4264, 14762, 4970, 5349, 11304, 4752, 8675, 14547, 4760]
def control0v : List Nat := [16024, 7494, 1850, 8020, 10462, 1860, 13584, 12937, 15849, 5406, 6129, 15112, 9114, 11560, 6118, 5807, 9647, 5564, 6416]
def control0a : List Nat := [13121, 16569, 25867, 39959, 45356, 55672, 59463, 73089, 94862, 105592, 113218, 116093, 125446, 144708, 131402, 143565, 164242, 151980, 173594, 158385, 158026, 138513, 119346, 122415, 112935, 107303, 99360, 65342, 68442, 66736, 53146, 44946, 33966, 31856, 24181, 11351, 5736]
theorem control0CubicStarEmpty : gate 16033 control0f control0h control0u control0v control0a = true := by decide
def control1f : List Nat := [5922, 5257, 1879, 9577, 8444, 6368, 6587, 9628, 12022, 14352, 12399, 2595, 5886, 11062, 7562, 1815, 13154, 8468, 10189, 1]
def control1h : List Nat := [7029, 13010, 3883, 6063, 13950, 495, 15863, 4450, 11981, 13168, 14870, 11364, 6375, 4380, 3555, 1435, 8857, 12150, 9604]
def control1u : List Nat := [4993, 173, 6308, 8699, 9874, 968, 10590, 10895, 15151, 5899, 13884, 3760, 13623, 2691, 2830, 7867, 7816, 14831]
def control1v : List Nat := [10825, 5577, 4156, 15664, 3147, 15478, 8293, 1298, 9169, 6315, 2950, 9721, 3241, 4556, 15599, 5713, 14377, 7577, 7636]
def control1a : List Nat := [6590, 12930, 11941, 23968, 36596, 30348, 53404, 58181, 55988, 88075, 81344, 102254, 110843, 109236, 116531, 128261, 135240, 148499, 142904, 134691, 154078, 129152, 133748, 112601, 123130, 110433, 104732, 77265, 68844, 52473, 50027, 40299, 38032, 40482, 31373, 19751, 4575]
theorem control1CubicStarEmpty : gate 16033 control1f control1h control1u control1v control1a = true := by decide
def control2f : List Nat := [5922, 5257, 1879, 9577, 8444, 6368, 6587, 9628, 12022, 14352, 12399, 2595, 5886, 11062, 7562, 1815, 13154, 8468, 10189, 1]
def control2h : List Nat := [4553, 5507, 316, 2199, 12595, 15484, 13392, 15702, 15911, 6742, 4468, 3414, 272, 13428, 8744, 12434, 3099, 10508, 15372]
def control2u : List Nat := [13717, 10909, 7706, 14820, 13724, 14959, 109, 7192, 12005, 3447, 14267, 13104, 8739, 5204, 5204, 3126, 3220, 4804]
def control2v : List Nat := [15119, 9078, 6677, 14872, 12223, 5062, 4391, 6894, 2207, 5216, 10849, 12990, 12751, 1586, 13893, 14061, 9877, 2648, 2069]
def control2a : List Nat := [9360, 16298, 13343, 26242, 46405, 56136, 61340, 81991, 106069, 103708, 112422, 120970, 114243, 125536, 131623, 139587, 151519, 169995, 182362, 167037, 163837, 156749, 127318, 109216, 100509, 90172, 74695, 73857, 73589, 71581, 52254, 35432, 35771, 29700, 16189, 6948, 1984]
theorem control2CubicStarEmpty : gate 16033 control2f control2h control2u control2v control2a = true := by decide
end RKCert.Portable.SDIRK8GenuineMixedQuinticEntireCubicStarEighth
end
