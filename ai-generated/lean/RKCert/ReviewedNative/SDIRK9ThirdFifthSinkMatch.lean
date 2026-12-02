module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFifthSinkMatch
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [52, 1]
def g0 : List Nat := [1]
def a0 : List Nat := []
def b0 : List Nat := [1]
theorem unit0_0 : window 233 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [179, 28, 1]
def g1 : List Nat := [218, 1]
def a1 : List Nat := [192]
def b1 : List Nat := [132, 41]
theorem unit1_0 : window 233 0 3 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [55, 175, 200, 49, 1]
def g2 : List Nat := [222, 107, 212, 1]
def a2 : List Nat := [112, 140, 117]
def b2 : List Nat := [221, 141, 58, 116]
theorem unit2_0 : window 233 0 7 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [105, 58, 5, 127, 1]
def g3 : List Nat := [20, 159, 164, 1]
def a3 : List Nat := [41, 188, 163]
def b3 : List Nat := [111, 97, 18, 70]
theorem unit3_0 : window 233 0 7 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [133, 144, 145, 49, 37, 1]
def g4 : List Nat := [74, 75, 91, 134, 1]
def a4 : List Nat := [2, 228, 131, 6]
def b4 : List Nat := [157, 16, 216, 218, 227]
theorem unit4_0 : window 233 0 8 f4 g4 a4 b4 = true := by decide
theorem unit4_8 : window 233 8 1 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [28, 68, 202, 170, 31, 41, 3, 80, 125, 145, 1]
def g5 : List Nat := [168, 44, 204, 127, 149, 203, 38, 76, 119, 1]
def a5 : List Nat := [216, 107, 84, 192, 46, 19, 165, 185, 85]
def b5 : List Nat := [7, 137, 210, 30, 125, 60, 36, 113, 168, 148]
theorem unit5_0 : window 233 0 8 f5 g5 a5 b5 = true := by decide
theorem unit5_8 : window 233 8 8 f5 g5 a5 b5 = true := by decide
theorem unit5_16 : window 233 16 3 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [231, 71, 200, 212, 52, 31, 15, 111, 230, 33, 148, 125, 91, 187, 29, 52, 215, 126, 131, 14, 18, 155, 199, 33, 131, 87, 220, 83, 40, 170, 164, 51, 51, 29, 188, 101, 218, 16, 207, 88, 99, 189, 214, 101, 82, 135, 8, 62, 201, 187, 16, 194, 73, 37, 186, 105, 100, 207, 70, 84, 23, 170, 44, 212, 1]
def g6 : List Nat := [92, 140, 230, 68, 232, 180, 213, 221, 63, 63, 164, 103, 188, 60, 116, 97, 221, 225, 118, 155, 99, 52, 119, 60, 14, 229, 36, 186, 47, 113, 99, 192, 71, 69, 213, 19, 63, 2, 155, 96, 99, 196, 105, 201, 140, 152, 44, 56, 118, 140, 19, 137, 76, 50, 37, 118, 72, 228, 40, 53, 84, 14, 140, 1]
def a6 : List Nat := [178, 76, 37, 209, 84, 157, 195, 85, 48, 152, 118, 179, 145, 71, 196, 27, 144, 104, 132, 163, 7, 146, 23, 167, 162, 165, 63, 205, 192, 187, 140, 43, 136, 140, 222, 184, 107, 125, 65, 200, 104, 20, 68, 161, 92, 191, 65, 150, 30, 195, 67, 159, 129, 168, 92, 102, 84, 183, 149, 229, 193, 203, 109]
def b6 : List Nat := [52, 84, 123, 92, 153, 80, 177, 127, 105, 183, 76, 110, 146, 75, 44, 2, 187, 165, 225, 74, 220, 164, 76, 43, 8, 182, 50, 141, 223, 147, 214, 96, 23, 214, 184, 101, 159, 164, 49, 225, 39, 145, 104, 129, 97, 13, 23, 126, 152, 70, 10, 108, 133, 62, 182, 117, 127, 80, 174, 159, 95, 220, 104, 124]
theorem unit6_0 : window 233 0 8 f6 g6 a6 b6 = true := by decide
theorem unit6_8 : window 233 8 8 f6 g6 a6 b6 = true := by decide
theorem unit6_16 : window 233 16 8 f6 g6 a6 b6 = true := by decide
theorem unit6_24 : window 233 24 8 f6 g6 a6 b6 = true := by decide
theorem unit6_32 : window 233 32 8 f6 g6 a6 b6 = true := by decide
theorem unit6_40 : window 233 40 8 f6 g6 a6 b6 = true := by decide
theorem unit6_48 : window 233 48 8 f6 g6 a6 b6 = true := by decide
theorem unit6_56 : window 233 56 8 f6 g6 a6 b6 = true := by decide
theorem unit6_64 : window 233 64 8 f6 g6 a6 b6 = true := by decide
theorem unit6_72 : window 233 72 8 f6 g6 a6 b6 = true := by decide
theorem unit6_80 : window 233 80 8 f6 g6 a6 b6 = true := by decide
theorem unit6_88 : window 233 88 8 f6 g6 a6 b6 = true := by decide
theorem unit6_96 : window 233 96 8 f6 g6 a6 b6 = true := by decide
theorem unit6_104 : window 233 104 8 f6 g6 a6 b6 = true := by decide
theorem unit6_112 : window 233 112 8 f6 g6 a6 b6 = true := by decide
theorem unit6_120 : window 233 120 7 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [182, 157, 47, 224, 224, 130, 139, 87, 88, 190, 217, 181, 9]
def g7 : List Nat := [229, 168, 131, 21, 34, 191, 34, 188, 154, 13, 46, 3, 64, 32, 55, 1]
def a7 : List Nat := [113, 120, 58, 3, 94, 171, 212, 117, 124, 122, 162, 3, 130, 144, 214]
def b7 : List Nat := [190, 109, 80, 79, 37, 96, 98, 199, 92, 124, 194, 171]
theorem unit7_0 : window 233 0 8 f7 g7 a7 b7 = true := by decide
theorem unit7_8 : window 233 8 8 f7 g7 a7 b7 = true := by decide
theorem unit7_16 : window 233 16 8 f7 g7 a7 b7 = true := by decide
theorem unit7_24 : window 233 24 3 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [25539, 64395, 34043, 1]
def g8 : List Nat := [5064, 56157, 1]
def a8 : List Nat := [39465, 24833]
def b8 : List Nat := [47405, 48511, 40704]
theorem unit8_0 : window 65537 0 5 f8 g8 a8 b8 = true := by decide
def f9 : List Nat := [39071, 20379, 63805, 63292, 10217, 57585, 25321, 4431, 642, 4575, 2932, 1316, 27750, 14207, 33812, 61690, 30153, 1]
def g9 : List Nat := [63769, 46993, 20540, 46308, 54956, 55904, 62962, 2449, 20538, 2532, 31783, 64455, 39009, 13406, 51408, 52413, 1]
def a9 : List Nat := [28285, 53974, 6976, 846, 36550, 62179, 58508, 18321, 42876, 28076, 30293, 62920, 22979, 49115, 12163, 58296]
def b9 : List Nat := [19149, 45133, 57519, 31052, 12865, 51357, 48742, 64258, 58897, 8620, 24750, 12354, 42668, 62730, 47128, 24197, 7241]
theorem unit9_0 : window 65537 0 8 f9 g9 a9 b9 = true := by decide
theorem unit9_8 : window 65537 8 8 f9 g9 a9 b9 = true := by decide
theorem unit9_16 : window 65537 16 8 f9 g9 a9 b9 = true := by decide
theorem unit9_24 : window 65537 24 8 f9 g9 a9 b9 = true := by decide
theorem unit9_32 : window 65537 32 1 f9 g9 a9 b9 = true := by decide
def f10 : List Nat := [56907, 48545, 56968, 45718, 26662, 23626, 5294, 22666, 26826, 43159, 26591, 46697, 63392, 42511, 1302, 57032, 38390, 1]
def g10 : List Nat := [50902, 37322, 25029, 45026, 42190, 11366, 58472, 55443, 61561, 43933, 41009, 39398, 63808, 13902, 53450, 29550, 1]
def a10 : List Nat := [45010, 61606, 39566, 59796, 20961, 65283, 17133, 32291, 48700, 63685, 47564, 45886, 47138, 59072, 60360, 29155]
def b10 : List Nat := [430, 31448, 60133, 6472, 13951, 48043, 38203, 2824, 7453, 22728, 39390, 52088, 63581, 45039, 37478, 31998, 36382]
theorem unit10_0 : window 65537 0 8 f10 g10 a10 b10 = true := by decide
theorem unit10_8 : window 65537 8 8 f10 g10 a10 b10 = true := by decide
theorem unit10_16 : window 65537 16 8 f10 g10 a10 b10 = true := by decide
theorem unit10_24 : window 65537 24 8 f10 g10 a10 b10 = true := by decide
theorem unit10_32 : window 65537 32 1 f10 g10 a10 b10 = true := by decide
def f11 : List Nat := [45988, 46281, 57235, 21172, 2669, 49021, 17529, 30097, 7790, 46473, 52614, 5012, 4724, 21303, 56319, 15996, 19935, 22373, 13019, 21118, 21797, 43664, 23961, 24330, 35833, 6496, 27102, 58659, 59203, 59291, 59509, 33052, 48558, 5484, 9201, 31060, 17816, 253, 40362, 42214, 27601, 4247, 28463, 3134, 52567, 43141, 6712, 57242, 37753, 45161, 29015, 25724, 9191, 1]
def g11 : List Nat := [2490, 15804, 10466, 53616, 46788, 40589, 26142, 45637, 16170, 21689, 16840, 1538, 13205, 65212, 25105, 7547, 17349, 6341, 63111, 30479, 28055, 20634, 51879, 61608, 18094, 64701, 24585, 11143, 58299, 25148, 64028, 818, 25349, 51784, 63028, 60714, 65226, 9028, 61518, 12746, 30590, 32073, 65395, 25027, 23020, 42236, 38058, 64099, 44400, 47881, 60175, 64995, 1]
def a11 : List Nat := [57418, 50378, 8702, 21840, 373, 9676, 40499, 18734, 2613, 9767, 8268, 59058, 45858, 57731, 4038, 6447, 29505, 61182, 36415, 13510, 17565, 17995, 65433, 60149, 55360, 59864, 61696, 15308, 30691, 12211, 23285, 9353, 62928, 45049, 33677, 62545, 16883, 11952, 34132, 43692, 38398, 56375, 53966, 5432, 62046, 33156, 20383, 30236, 24743, 61969, 18305, 571]
def b11 : List Nat := [34958, 51159, 45212, 34906, 34015, 9599, 9510, 54228, 27286, 36084, 57367, 560, 62721, 29407, 23216, 46049, 45646, 52467, 47518, 9346, 24320, 34386, 59169, 27005, 24967, 55850, 52456, 37153, 58340, 36158, 48743, 2034, 28226, 14795, 106, 37946, 36072, 48491, 2, 38299, 29828, 8357, 57290, 49486, 13722, 29360, 48093, 59886, 45005, 9808, 4278, 60334, 64966]
theorem unit11_0 : window 65537 0 8 f11 g11 a11 b11 = true := by decide
theorem unit11_8 : window 65537 8 8 f11 g11 a11 b11 = true := by decide
theorem unit11_16 : window 65537 16 8 f11 g11 a11 b11 = true := by decide
theorem unit11_24 : window 65537 24 8 f11 g11 a11 b11 = true := by decide
theorem unit11_32 : window 65537 32 8 f11 g11 a11 b11 = true := by decide
theorem unit11_40 : window 65537 40 8 f11 g11 a11 b11 = true := by decide
theorem unit11_48 : window 65537 48 8 f11 g11 a11 b11 = true := by decide
theorem unit11_56 : window 65537 56 8 f11 g11 a11 b11 = true := by decide
theorem unit11_64 : window 65537 64 8 f11 g11 a11 b11 = true := by decide
theorem unit11_72 : window 65537 72 8 f11 g11 a11 b11 = true := by decide
theorem unit11_80 : window 65537 80 8 f11 g11 a11 b11 = true := by decide
theorem unit11_88 : window 65537 88 8 f11 g11 a11 b11 = true := by decide
theorem unit11_96 : window 65537 96 8 f11 g11 a11 b11 = true := by decide
theorem unit11_104 : window 65537 104 1 f11 g11 a11 b11 = true := by decide
def f12 : List Nat := [55759, 57929, 41634, 10641, 33725, 50768, 35542, 52762, 17213, 53863, 15797, 60995, 6236]
def g12 : List Nat := [39357, 16941, 50217, 30238, 6135, 59096, 11465, 16872, 8168, 2182, 59535, 13877, 26041, 32714, 32908, 1]
def a12 : List Nat := [18622, 54368, 41813, 62817, 64869, 41499, 20953, 25802, 39276, 50400, 24759, 40218, 41242, 18489, 750]
def b12 : List Nat := [46268, 40911, 21696, 38242, 16515, 6532, 34603, 40338, 55774, 61615, 1420, 41664]
theorem unit12_0 : window 65537 0 8 f12 g12 a12 b12 = true := by decide
theorem unit12_8 : window 65537 8 8 f12 g12 a12 b12 = true := by decide
theorem unit12_16 : window 65537 16 8 f12 g12 a12 b12 = true := by decide
theorem unit12_24 : window 65537 24 3 f12 g12 a12 b12 = true := by decide
end RKCert.Portable.SDIRK9ThirdFifthSinkMatch
end
