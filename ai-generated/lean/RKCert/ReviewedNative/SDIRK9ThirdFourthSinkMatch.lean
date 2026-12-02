module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFourthSinkMatch
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [68, 1]
def g0 : List Nat := [1]
def a0 : List Nat := []
def b0 : List Nat := [1]
theorem unit0_0 : window 233 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [88, 120, 1]
def g1 : List Nat := [224, 1]
def a1 : List Nat := [86]
def b1 : List Nat := [90, 147]
theorem unit1_0 : window 233 0 3 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [136, 6, 217, 1]
def g2 : List Nat := [109, 39, 1]
def a2 : List Nat := [117, 32]
def b2 : List Nat := [40, 12, 201]
theorem unit2_0 : window 233 0 5 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [119, 210, 156, 132, 12, 198, 76, 4, 190, 202, 78, 153, 185, 86, 70, 90, 71, 194, 222, 197, 135, 43, 103, 40, 85, 50, 229, 155, 142, 210, 58, 140, 140, 116, 179, 172, 89, 59, 116, 169, 178, 105, 210, 172, 86, 172, 87, 57, 20, 32, 203, 223, 219, 230, 111, 211, 172, 218, 11, 217, 151, 163, 158, 98, 128, 61, 36, 4, 35, 112, 95, 185, 225, 177, 97, 218, 127, 33, 188, 15, 230, 84, 181, 34, 214, 164, 29, 148, 142, 220, 80, 232, 134, 160, 39, 77, 10, 212, 8, 127, 72, 17, 230, 224, 36, 149, 9, 222, 199, 212, 159, 125, 105, 62, 1]
def g3 : List Nat := [63, 141, 227, 84, 21, 167, 0, 98, 33, 184, 222, 184, 183, 131, 224, 118, 77, 192, 80, 183, 187, 209, 90, 60, 12, 106, 218, 219, 179, 74, 80, 197, 50, 180, 201, 89, 14, 33, 127, 29, 162, 49, 132, 5, 69, 190, 162, 55, 38, 132, 17, 11, 204, 63, 125, 167, 115, 146, 1, 206, 75, 148, 103, 167, 178, 137, 126, 169, 84, 135, 230, 217, 63, 109, 220, 170, 18, 115, 173, 190, 206, 35, 101, 194, 165, 18, 85, 180, 28, 208, 180, 57, 17, 141, 61, 152, 62, 94, 193, 95, 230, 75, 146, 49, 148, 123, 224, 50, 229, 202, 155, 185, 165, 1]
def a3 : List Nat := [134, 63, 198, 209, 103, 194, 19, 125, 23, 134, 165, 44, 167, 56, 196, 1, 176, 227, 104, 98, 230, 205, 169, 102, 14, 103, 15, 151, 31, 14, 12, 34, 180, 61, 10, 78, 121, 57, 207, 214, 61, 154, 190, 69, 91, 63, 128, 112, 64, 194, 210, 218, 73, 52, 37, 2, 7, 86, 228, 107, 68, 89, 13, 108, 177, 92, 143, 106, 155, 180, 195, 185, 208, 20, 81, 58, 100, 139, 109, 145, 84, 52, 212, 164, 0, 95, 9, 117, 174, 138, 84, 56, 16, 56, 165, 204, 44, 155, 200, 78, 55, 199, 110, 26, 15, 184, 60, 119, 96, 31, 213, 171, 119]
def b3 : List Nat := [224, 98, 29, 70, 36, 174, 156, 84, 219, 58, 118, 125, 87, 78, 21, 34, 130, 135, 98, 142, 62, 119, 104, 24, 179, 21, 209, 58, 190, 211, 206, 159, 53, 69, 79, 96, 149, 161, 153, 71, 84, 110, 13, 175, 32, 76, 113, 216, 40, 172, 199, 201, 149, 158, 51, 179, 121, 29, 21, 37, 204, 132, 163, 120, 88, 86, 136, 69, 161, 76, 13, 170, 89, 191, 58, 22, 170, 79, 90, 63, 168, 9, 109, 216, 177, 65, 125, 15, 163, 92, 185, 166, 26, 117, 185, 187, 198, 32, 207, 113, 17, 203, 14, 10, 134, 209, 69, 40, 97, 37, 225, 160, 203, 114]
theorem unit3_0 : window 233 0 8 f3 g3 a3 b3 = true := by decide
theorem unit3_8 : window 233 8 8 f3 g3 a3 b3 = true := by decide
theorem unit3_16 : window 233 16 8 f3 g3 a3 b3 = true := by decide
theorem unit3_24 : window 233 24 8 f3 g3 a3 b3 = true := by decide
theorem unit3_32 : window 233 32 8 f3 g3 a3 b3 = true := by decide
theorem unit3_40 : window 233 40 8 f3 g3 a3 b3 = true := by decide
theorem unit3_48 : window 233 48 8 f3 g3 a3 b3 = true := by decide
theorem unit3_56 : window 233 56 8 f3 g3 a3 b3 = true := by decide
theorem unit3_64 : window 233 64 8 f3 g3 a3 b3 = true := by decide
theorem unit3_72 : window 233 72 8 f3 g3 a3 b3 = true := by decide
theorem unit3_80 : window 233 80 8 f3 g3 a3 b3 = true := by decide
theorem unit3_88 : window 233 88 8 f3 g3 a3 b3 = true := by decide
theorem unit3_96 : window 233 96 8 f3 g3 a3 b3 = true := by decide
theorem unit3_104 : window 233 104 8 f3 g3 a3 b3 = true := by decide
theorem unit3_112 : window 233 112 8 f3 g3 a3 b3 = true := by decide
theorem unit3_120 : window 233 120 8 f3 g3 a3 b3 = true := by decide
theorem unit3_128 : window 233 128 8 f3 g3 a3 b3 = true := by decide
theorem unit3_136 : window 233 136 8 f3 g3 a3 b3 = true := by decide
theorem unit3_144 : window 233 144 8 f3 g3 a3 b3 = true := by decide
theorem unit3_152 : window 233 152 8 f3 g3 a3 b3 = true := by decide
theorem unit3_160 : window 233 160 8 f3 g3 a3 b3 = true := by decide
theorem unit3_168 : window 233 168 8 f3 g3 a3 b3 = true := by decide
theorem unit3_176 : window 233 176 8 f3 g3 a3 b3 = true := by decide
theorem unit3_184 : window 233 184 8 f3 g3 a3 b3 = true := by decide
theorem unit3_192 : window 233 192 8 f3 g3 a3 b3 = true := by decide
theorem unit3_200 : window 233 200 8 f3 g3 a3 b3 = true := by decide
theorem unit3_208 : window 233 208 8 f3 g3 a3 b3 = true := by decide
theorem unit3_216 : window 233 216 8 f3 g3 a3 b3 = true := by decide
theorem unit3_224 : window 233 224 3 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [136, 225, 158, 206, 151, 5, 123, 144, 153, 61, 61, 115, 85]
def g4 : List Nat := [86, 223, 47, 215, 25, 50, 103, 199, 208, 214, 110, 25, 103, 142, 45, 92, 203, 218, 1]
def a4 : List Nat := [195, 163, 41, 178, 62, 138, 27, 7, 182, 86, 186, 65, 91, 74, 213, 129, 39, 37]
def b4 : List Nat := [117, 72, 119, 136, 4, 16, 0, 5, 118, 166, 10, 117]
theorem unit4_0 : window 233 0 8 f4 g4 a4 b4 = true := by decide
theorem unit4_8 : window 233 8 8 f4 g4 a4 b4 = true := by decide
theorem unit4_16 : window 233 16 8 f4 g4 a4 b4 = true := by decide
theorem unit4_24 : window 233 24 6 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [30254, 1]
def g5 : List Nat := [1]
def a5 : List Nat := []
def b5 : List Nat := [1]
theorem unit5_0 : window 65537 0 1 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [43383, 22113, 1]
def g6 : List Nat := [28338, 1]
def a6 : List Nat := [24904]
def b6 : List Nat := [32395, 40633]
theorem unit6_0 : window 65537 0 3 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [37617, 59214, 54540, 2697, 1]
def g7 : List Nat := [19905, 224, 53178, 1]
def a7 : List Nat := [63296, 38639, 34387]
def b7 : List Nat := [48687, 53425, 38526, 31150]
theorem unit7_0 : window 65537 0 7 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [34277, 107, 20751, 58119, 59842, 1]
def g8 : List Nat := [297, 56450, 45180, 64212, 1]
def a8 : List Nat := [56312, 8669, 5148, 20963]
def b8 : List Nat := [20265, 11884, 24873, 47973, 44574]
theorem unit8_0 : window 65537 0 8 f8 g8 a8 b8 = true := by decide
theorem unit8_8 : window 65537 8 1 f8 g8 a8 b8 = true := by decide
def f9 : List Nat := [24395, 1051, 51954, 31285, 54499, 43449, 3089, 9904, 1]
def g9 : List Nat := [24099, 50753, 63592, 33534, 42510, 22389, 19906, 1]
def a9 : List Nat := [2363, 47252, 50079, 32998, 63449, 7510, 16915]
def b9 : List Nat := [9862, 60585, 32513, 40984, 41978, 58212, 25323, 48622]
theorem unit9_0 : window 65537 0 8 f9 g9 a9 b9 = true := by decide
theorem unit9_8 : window 65537 8 7 f9 g9 a9 b9 = true := by decide
def f10 : List Nat := [55982, 20144, 42751, 51792, 62343, 9335, 19867, 15889, 47421, 50011, 23472, 35435, 41972, 47428, 7211, 31204, 59697, 11013, 42131, 55801, 12772, 7841, 1]
def g10 : List Nat := [19079, 44880, 62521, 18955, 43673, 26313, 34169, 30373, 23822, 34924, 34078, 42140, 7159, 20282, 63855, 65062, 19393, 54976, 64761, 56788, 28433, 1]
def a10 : List Nat := [44831, 55294, 60197, 14444, 35812, 52204, 15341, 28038, 58938, 24040, 45207, 32783, 59488, 3172, 51300, 54349, 45463, 16029, 47168, 12174, 64413]
def b10 : List Nat := [56895, 28061, 3046, 52093, 25396, 55524, 31016, 45725, 46380, 6183, 58453, 50941, 50735, 637, 2861, 59701, 14302, 27816, 61453, 28432, 42516, 1124]
theorem unit10_0 : window 65537 0 8 f10 g10 a10 b10 = true := by decide
theorem unit10_8 : window 65537 8 8 f10 g10 a10 b10 = true := by decide
theorem unit10_16 : window 65537 16 8 f10 g10 a10 b10 = true := by decide
theorem unit10_24 : window 65537 24 8 f10 g10 a10 b10 = true := by decide
theorem unit10_32 : window 65537 32 8 f10 g10 a10 b10 = true := by decide
theorem unit10_40 : window 65537 40 3 f10 g10 a10 b10 = true := by decide
def f11 : List Nat := [30848, 35994, 4127, 49450, 7451, 2381, 59288, 12446, 20097, 31959, 13884, 47557, 57300, 54680, 3843, 16597, 51139, 8286, 26283, 20959, 38828, 17370, 1042, 24484, 38649, 48327, 2865, 29727, 20454, 10228, 37183, 37492, 58605, 13510, 11399, 56657, 18917, 46199, 33452, 28659, 317, 50358, 4184, 21829, 53691, 30689, 25749, 56455, 64997, 7253, 6009, 60636, 50286, 10804, 41360, 42670, 46805, 22150, 17134, 37946, 33688, 47223, 2100, 16626, 59409, 37928, 56009, 32506, 3583, 28789, 39366, 30781, 12066, 22246, 5250, 10136, 63375, 65083, 1]
def g11 : List Nat := [43222, 21164, 33739, 48005, 53298, 24800, 21113, 21779, 17503, 48280, 48317, 54177, 56943, 39636, 65306, 20862, 47237, 60626, 23696, 44481, 38476, 53153, 42201, 55912, 20351, 8200, 39477, 39507, 40524, 62661, 23317, 3281, 57517, 18640, 56599, 19483, 53959, 48290, 27651, 46059, 16969, 35551, 29959, 17706, 50106, 145, 50480, 40502, 51816, 9208, 18653, 36397, 14897, 12295, 52354, 45531, 33689, 57427, 53002, 61736, 10105, 60326, 36312, 4787, 28511, 23864, 41951, 11947, 58216, 31907, 45045, 29810, 34937, 22177, 649, 26225, 8529, 1]
def a11 : List Nat := [36210, 979, 60091, 58114, 36219, 10403, 62645, 64320, 48669, 8401, 12005, 47030, 1391, 45698, 13832, 62711, 25250, 59809, 13624, 54995, 1875, 1244, 59759, 11638, 51989, 21532, 36130, 63742, 65059, 9542, 54150, 5413, 10615, 33596, 19050, 26197, 61816, 40279, 41438, 8514, 6367, 50824, 59763, 50067, 35417, 7513, 1975, 61434, 5459, 1240, 35042, 46959, 57776, 62684, 33934, 41153, 60870, 64671, 1027, 63927, 39619, 30897, 34179, 3267, 10007, 31824, 48890, 50606, 32149, 1948, 46611, 25594, 57339, 20733, 48149, 53165, 64178]
def b11 : List Nat := [32708, 23050, 58522, 12827, 18615, 47460, 389, 51797, 3619, 25478, 1152, 43274, 34880, 59345, 11943, 34738, 51822, 916, 12417, 29488, 19638, 23700, 47186, 26649, 19850, 48670, 46940, 41234, 4237, 56683, 21315, 63025, 24138, 29869, 48298, 24702, 13696, 30313, 13354, 45620, 17524, 57868, 36262, 14077, 57460, 1640, 3221, 18632, 62099, 51372, 64699, 22942, 59399, 44172, 45886, 25178, 39839, 515, 40693, 7042, 39490, 17019, 10600, 47945, 65303, 19674, 53536, 55057, 10430, 54699, 6078, 24499, 41507, 12090, 61677, 19494, 59894, 1359]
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
theorem unit11_104 : window 65537 104 8 f11 g11 a11 b11 = true := by decide
theorem unit11_112 : window 65537 112 8 f11 g11 a11 b11 = true := by decide
theorem unit11_120 : window 65537 120 8 f11 g11 a11 b11 = true := by decide
theorem unit11_128 : window 65537 128 8 f11 g11 a11 b11 = true := by decide
theorem unit11_136 : window 65537 136 8 f11 g11 a11 b11 = true := by decide
theorem unit11_144 : window 65537 144 8 f11 g11 a11 b11 = true := by decide
theorem unit11_152 : window 65537 152 3 f11 g11 a11 b11 = true := by decide
def f12 : List Nat := [64175, 24723, 51401, 2040, 29937, 28979, 36096, 23695, 51959, 7941, 6233, 31993, 14388]
def g12 : List Nat := [7537, 38582, 38521, 65092, 2770, 21284, 55030, 24681, 56152, 12948, 17375, 45707, 9534, 16038, 21917, 63770, 34944, 10966, 1]
def a12 : List Nat := [19611, 45250, 12043, 24717, 53459, 19708, 43988, 48635, 29010, 10688, 42607, 43655, 12567, 64045, 37884, 43589, 45785, 934]
def b12 : List Nat := [46499, 3897, 54217, 15988, 26001, 23658, 34503, 26242, 7322, 55404, 49355, 62230]
theorem unit12_0 : window 65537 0 8 f12 g12 a12 b12 = true := by decide
theorem unit12_8 : window 65537 8 8 f12 g12 a12 b12 = true := by decide
theorem unit12_16 : window 65537 16 8 f12 g12 a12 b12 = true := by decide
theorem unit12_24 : window 65537 24 6 f12 g12 a12 b12 = true := by decide
end RKCert.Portable.SDIRK9ThirdFourthSinkMatch
end
