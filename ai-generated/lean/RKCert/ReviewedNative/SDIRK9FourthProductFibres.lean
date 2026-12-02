module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FourthProductFibres
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [59, 1]
def g0 : List Nat := [1]
def a0 : List Nat := []
def b0 : List Nat := [1]
theorem unit0_0 : window 191 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [91, 1]
def g1 : List Nat := [1]
def a1 : List Nat := []
def b1 : List Nat := [1]
theorem unit1_0 : window 191 0 1 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [105, 37, 11, 1]
def g2 : List Nat := [81, 89, 1]
def a2 : List Nat := [143, 142]
def b2 : List Nat := [8, 46, 49]
theorem unit2_0 : window 191 0 5 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [44, 29, 110, 1]
def g3 : List Nat := [61, 43, 1]
def a3 : List Nat := [22, 184]
def b3 : List Nat := [100, 65, 7]
theorem unit3_0 : window 191 0 5 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [47, 149, 35, 113, 1]
def g4 : List Nat := [181, 12, 168, 1]
def a4 : List Nat := [11, 158, 4]
def b4 : List Nat := [128, 86, 62, 187]
theorem unit4_0 : window 191 0 7 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [40, 44, 30, 148, 21, 111, 48, 80, 68, 121, 51, 183, 154, 36, 1]
def g5 : List Nat := [63, 30, 140, 19, 100, 64, 187, 157, 87, 8, 179, 153, 3, 1]
def a5 : List Nat := [188, 53, 173, 185, 15, 156, 130, 159, 168, 39, 100, 36, 64]
def b5 : List Nat := [105, 67, 35, 186, 51, 117, 31, 9, 52, 5, 181, 18, 144, 127]
theorem unit5_0 : window 191 0 8 f5 g5 a5 b5 = true := by decide
theorem unit5_8 : window 191 8 8 f5 g5 a5 b5 = true := by decide
theorem unit5_16 : window 191 16 8 f5 g5 a5 b5 = true := by decide
theorem unit5_24 : window 191 24 3 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [131, 107, 45, 10, 68, 136, 112, 4, 144, 47, 63, 17, 28, 145, 139, 127, 117, 187, 53, 115, 63, 16, 142, 46, 94, 149, 1]
def g6 : List Nat := [132, 127, 113, 15, 5, 42, 144, 180, 126, 2, 177, 34, 77, 124, 181, 9, 174, 31, 189, 138, 13, 189, 59, 175, 89, 1]
def a6 : List Nat := [67, 137, 8, 18, 37, 38, 108, 93, 89, 38, 143, 87, 98, 81, 78, 20, 143, 179, 25, 16, 144, 178, 187, 101, 53]
def b6 : List Nat := [84, 163, 146, 25, 53, 75, 100, 74, 155, 81, 89, 19, 146, 131, 186, 123, 20, 126, 20, 165, 85, 79, 60, 105, 157, 138]
theorem unit6_0 : window 191 0 8 f6 g6 a6 b6 = true := by decide
theorem unit6_8 : window 191 8 8 f6 g6 a6 b6 = true := by decide
theorem unit6_16 : window 191 16 8 f6 g6 a6 b6 = true := by decide
theorem unit6_24 : window 191 24 8 f6 g6 a6 b6 = true := by decide
theorem unit6_32 : window 191 32 8 f6 g6 a6 b6 = true := by decide
theorem unit6_40 : window 191 40 8 f6 g6 a6 b6 = true := by decide
theorem unit6_48 : window 191 48 3 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [93, 172, 91, 39, 146, 82, 21, 188, 50, 48, 67, 163, 8, 5, 133, 11, 172, 21, 173, 187, 131, 92, 68, 109, 30, 102, 173, 1]
def g7 : List Nat := [3, 166, 75, 91, 158, 80, 71, 41, 4, 42, 48, 94, 181, 98, 8, 104, 111, 184, 54, 186, 10, 148, 113, 68, 137, 103, 1]
def a7 : List Nat := [8, 73, 48, 61, 127, 98, 28, 91, 58, 118, 111, 5, 50, 10, 15, 88, 33, 17, 169, 175, 164, 7, 10, 108, 123, 14]
def b7 : List Nat := [7, 138, 25, 26, 152, 32, 81, 99, 139, 55, 166, 7, 35, 174, 15, 126, 153, 107, 86, 168, 0, 94, 43, 164, 77, 43, 177]
theorem unit7_0 : window 191 0 8 f7 g7 a7 b7 = true := by decide
theorem unit7_8 : window 191 8 8 f7 g7 a7 b7 = true := by decide
theorem unit7_16 : window 191 16 8 f7 g7 a7 b7 = true := by decide
theorem unit7_24 : window 191 24 8 f7 g7 a7 b7 = true := by decide
theorem unit7_32 : window 191 32 8 f7 g7 a7 b7 = true := by decide
theorem unit7_40 : window 191 40 8 f7 g7 a7 b7 = true := by decide
theorem unit7_48 : window 191 48 5 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [139, 164, 111, 164, 77, 26, 140, 147, 26, 92, 115, 187, 104, 172, 74, 135, 136, 37, 119, 171, 142, 65, 83, 116, 185, 87, 22, 60, 75, 26, 77, 9, 180, 92, 179, 156, 179, 149, 74, 81, 158, 87, 151, 10, 56, 177, 1]
def g8 : List Nat := [182, 148, 104, 146, 158, 148, 138, 163, 38, 187, 15, 150, 137, 75, 188, 165, 19, 178, 77, 82, 118, 148, 25, 91, 77, 189, 93, 102, 104, 5, 137, 57, 46, 142, 165, 184, 114, 3, 181, 144, 100, 99, 154, 129, 167, 1]
def a8 : List Nat := [80, 139, 121, 47, 167, 90, 178, 78, 11, 12, 134, 117, 21, 181, 65, 0, 93, 132, 105, 103, 138, 145, 177, 5, 179, 110, 60, 131, 163, 174, 103, 21, 114, 89, 113, 77, 183, 165, 140, 84, 150, 142, 74, 48, 132]
def b8 : List Nat := [47, 133, 139, 183, 124, 158, 157, 126, 160, 2, 127, 170, 131, 96, 155, 46, 174, 89, 8, 144, 112, 156, 63, 107, 167, 111, 10, 180, 17, 114, 9, 15, 114, 43, 157, 173, 23, 27, 182, 159, 83, 107, 100, 131, 160, 59]
theorem unit8_0 : window 191 0 8 f8 g8 a8 b8 = true := by decide
theorem unit8_8 : window 191 8 8 f8 g8 a8 b8 = true := by decide
theorem unit8_16 : window 191 16 8 f8 g8 a8 b8 = true := by decide
theorem unit8_24 : window 191 24 8 f8 g8 a8 b8 = true := by decide
theorem unit8_32 : window 191 32 8 f8 g8 a8 b8 = true := by decide
theorem unit8_40 : window 191 40 8 f8 g8 a8 b8 = true := by decide
theorem unit8_48 : window 191 48 8 f8 g8 a8 b8 = true := by decide
theorem unit8_56 : window 191 56 8 f8 g8 a8 b8 = true := by decide
theorem unit8_64 : window 191 64 8 f8 g8 a8 b8 = true := by decide
theorem unit8_72 : window 191 72 8 f8 g8 a8 b8 = true := by decide
theorem unit8_80 : window 191 80 8 f8 g8 a8 b8 = true := by decide
theorem unit8_88 : window 191 88 3 f8 g8 a8 b8 = true := by decide
def f9 : List Nat := [134, 62, 62, 19, 188, 92, 1, 35, 36, 155, 20, 102, 38, 147, 60, 16, 4, 190, 40, 143, 28, 135, 169, 69, 11, 8, 73, 166, 102, 117, 51, 28, 48, 72, 94, 45, 27, 140, 156, 74, 18, 153, 179, 10, 75, 125, 160, 113, 154, 181, 129, 33, 84, 8, 10, 84, 63, 113, 74, 1]
def g9 : List Nat := [10, 63, 87, 113, 3, 171, 7, 57, 63, 5, 58, 34, 112, 44, 186, 182, 101, 75, 21, 149, 180, 86, 19, 145, 89, 132, 12, 75, 78, 170, 96, 168, 34, 105, 117, 1, 142, 52, 185, 57, 15, 139, 83, 86, 45, 44, 164, 4, 26, 138, 65, 116, 141, 138, 15, 23, 137, 186, 1]
def a9 : List Nat := [172, 57, 13, 9, 130, 48, 56, 159, 35, 96, 44, 114, 17, 62, 76, 39, 177, 33, 17, 69, 33, 9, 173, 76, 27, 122, 51, 150, 70, 95, 120, 181, 51, 186, 114, 58, 44, 165, 56, 87, 127, 171, 2, 36, 53, 127, 66, 15, 71, 172, 127, 164, 173, 97, 128, 81, 45, 26]
def b9 : List Nat := [121, 177, 20, 20, 26, 140, 92, 67, 39, 190, 148, 159, 184, 7, 30, 70, 72, 116, 153, 38, 122, 82, 33, 140, 65, 14, 153, 76, 96, 2, 99, 41, 165, 30, 47, 60, 145, 27, 95, 188, 147, 28, 6, 147, 115, 83, 71, 54, 69, 72, 45, 160, 166, 1, 24, 143, 88, 2, 165]
theorem unit9_0 : window 191 0 8 f9 g9 a9 b9 = true := by decide
theorem unit9_8 : window 191 8 8 f9 g9 a9 b9 = true := by decide
theorem unit9_16 : window 191 16 8 f9 g9 a9 b9 = true := by decide
theorem unit9_24 : window 191 24 8 f9 g9 a9 b9 = true := by decide
theorem unit9_32 : window 191 32 8 f9 g9 a9 b9 = true := by decide
theorem unit9_40 : window 191 40 8 f9 g9 a9 b9 = true := by decide
theorem unit9_48 : window 191 48 8 f9 g9 a9 b9 = true := by decide
theorem unit9_56 : window 191 56 8 f9 g9 a9 b9 = true := by decide
theorem unit9_64 : window 191 64 8 f9 g9 a9 b9 = true := by decide
theorem unit9_72 : window 191 72 8 f9 g9 a9 b9 = true := by decide
theorem unit9_80 : window 191 80 8 f9 g9 a9 b9 = true := by decide
theorem unit9_88 : window 191 88 8 f9 g9 a9 b9 = true := by decide
theorem unit9_96 : window 191 96 8 f9 g9 a9 b9 = true := by decide
theorem unit9_104 : window 191 104 8 f9 g9 a9 b9 = true := by decide
theorem unit9_112 : window 191 112 5 f9 g9 a9 b9 = true := by decide
def f10 : List Nat := [46, 1]
def g10 : List Nat := [1]
def a10 : List Nat := []
def b10 : List Nat := [1]
theorem unit10_0 : window 233 0 1 f10 g10 a10 b10 = true := by decide
def f11 : List Nat := [131, 224, 98, 1]
def g11 : List Nat := [78, 57, 1]
def a11 : List Nat := [116, 49]
def b11 : List Nat := [83, 205, 184]
theorem unit11_0 : window 233 0 5 f11 g11 a11 b11 = true := by decide
def f12 : List Nat := [150, 65, 19, 130, 1]
def g12 : List Nat := [63, 107, 37, 1]
def a12 : List Nat := [15, 5, 47]
def b12 : List Nat := [201, 186, 51, 186]
theorem unit12_0 : window 233 0 7 f12 g12 a12 b12 = true := by decide
def f13 : List Nat := [45, 217, 50, 27, 93, 133, 172, 54, 186, 11, 108, 2, 148, 170, 224, 63, 148, 126, 65, 7, 213, 206, 227, 99, 123, 59, 173, 231, 17, 128, 92, 46, 61, 71, 79, 158, 213, 131, 158, 120, 21, 136, 77, 199, 121, 39, 6, 5, 60, 185, 86, 195, 142, 123, 90, 52, 76, 120, 109, 24, 55, 199, 119, 118, 90, 129, 3, 215, 1]
def g13 : List Nat := [159, 75, 174, 88, 80, 226, 128, 156, 149, 45, 68, 56, 127, 90, 33, 133, 68, 188, 112, 192, 44, 23, 151, 93, 106, 86, 63, 25, 12, 167, 207, 186, 54, 65, 208, 120, 173, 19, 100, 84, 157, 75, 33, 15, 106, 194, 88, 146, 16, 105, 101, 155, 13, 65, 8, 142, 18, 40, 160, 129, 133, 54, 100, 63, 180, 119, 190, 1]
def a13 : List Nat := [203, 20, 10, 36, 10, 3, 110, 136, 221, 214, 103, 130, 147, 121, 42, 99, 215, 30, 79, 87, 94, 158, 30, 106, 203, 154, 127, 96, 67, 28, 104, 21, 184, 58, 24, 92, 50, 209, 110, 192, 156, 99, 132, 75, 102, 215, 54, 48, 113, 7, 72, 25, 49, 121, 60, 39, 72, 228, 124, 19, 212, 218, 122, 177, 212, 41, 182]
def b13 : List Nat := [199, 192, 178, 217, 197, 4, 213, 155, 164, 118, 111, 205, 226, 83, 62, 136, 112, 50, 156, 137, 148, 96, 125, 176, 124, 159, 31, 124, 151, 30, 2, 121, 131, 216, 190, 53, 37, 109, 154, 117, 2, 50, 164, 98, 56, 77, 101, 23, 22, 132, 39, 222, 193, 145, 55, 99, 157, 160, 163, 8, 183, 9, 93, 79, 122, 140, 69, 51]
theorem unit13_0 : window 233 0 8 f13 g13 a13 b13 = true := by decide
theorem unit13_8 : window 233 8 8 f13 g13 a13 b13 = true := by decide
theorem unit13_16 : window 233 16 8 f13 g13 a13 b13 = true := by decide
theorem unit13_24 : window 233 24 8 f13 g13 a13 b13 = true := by decide
theorem unit13_32 : window 233 32 8 f13 g13 a13 b13 = true := by decide
theorem unit13_40 : window 233 40 8 f13 g13 a13 b13 = true := by decide
theorem unit13_48 : window 233 48 8 f13 g13 a13 b13 = true := by decide
theorem unit13_56 : window 233 56 8 f13 g13 a13 b13 = true := by decide
theorem unit13_64 : window 233 64 8 f13 g13 a13 b13 = true := by decide
theorem unit13_72 : window 233 72 8 f13 g13 a13 b13 = true := by decide
theorem unit13_80 : window 233 80 8 f13 g13 a13 b13 = true := by decide
theorem unit13_88 : window 233 88 8 f13 g13 a13 b13 = true := by decide
theorem unit13_96 : window 233 96 8 f13 g13 a13 b13 = true := by decide
theorem unit13_104 : window 233 104 8 f13 g13 a13 b13 = true := by decide
theorem unit13_112 : window 233 112 8 f13 g13 a13 b13 = true := by decide
theorem unit13_120 : window 233 120 8 f13 g13 a13 b13 = true := by decide
theorem unit13_128 : window 233 128 7 f13 g13 a13 b13 = true := by decide
def f14 : List Nat := [139, 231, 115, 151, 206, 95, 15, 124, 149, 213, 227, 4, 176, 191, 100, 231, 20, 35, 54, 159, 195, 223, 148, 89, 104, 14, 131, 99, 33, 108, 76, 47, 58, 30, 87, 155, 184, 26, 175, 58, 227, 88, 100, 124, 223, 90, 48, 148, 182, 210, 52, 38, 35, 68, 157, 185, 36, 171, 99, 16, 74, 103, 76, 216, 45, 52, 127, 155, 112, 119, 32, 187, 77, 0, 139, 139, 225, 212, 156, 232, 195, 169, 202, 34, 146, 180, 182, 26, 75, 154, 71, 149, 44, 146, 9, 65, 32, 211, 8, 108, 231, 86, 3, 205, 70, 139, 187, 112, 1]
def g14 : List Nat := [215, 150, 118, 51, 80, 33, 120, 40, 50, 117, 38, 176, 211, 40, 122, 60, 33, 105, 107, 203, 2, 171, 104, 156, 25, 108, 181, 230, 49, 61, 138, 184, 141, 7, 173, 188, 36, 57, 89, 217, 153, 127, 215, 153, 98, 139, 222, 78, 183, 138, 149, 15, 230, 94, 29, 55, 97, 158, 83, 171, 24, 117, 231, 76, 224, 126, 196, 143, 206, 78, 104, 9, 38, 115, 187, 154, 206, 42, 7, 192, 177, 105, 130, 231, 138, 3, 83, 42, 54, 176, 224, 219, 180, 98, 115, 146, 207, 199, 222, 40, 141, 98, 133, 166, 99, 110, 201, 1]
def a14 : List Nat := [67, 154, 78, 153, 59, 11, 229, 19, 89, 147, 81, 189, 205, 34, 74, 162, 50, 183, 11, 95, 74, 20, 221, 184, 169, 46, 202, 157, 19, 13, 193, 135, 181, 230, 36, 56, 163, 138, 57, 191, 27, 80, 76, 25, 183, 63, 156, 146, 225, 62, 194, 71, 183, 141, 125, 130, 126, 201, 78, 114, 1, 224, 117, 11, 6, 135, 49, 41, 20, 117, 72, 203, 8, 42, 216, 158, 231, 204, 111, 106, 214, 92, 140, 94, 148, 69, 108, 202, 207, 64, 132, 2, 148, 223, 62, 110, 148, 137, 12, 131, 184, 157, 81, 107, 43, 7, 45]
def b14 : List Nat := [129, 108, 183, 23, 205, 21, 88, 109, 180, 18, 120, 174, 32, 33, 67, 45, 25, 107, 163, 91, 207, 48, 127, 223, 30, 112, 67, 187, 111, 5, 72, 23, 210, 226, 129, 73, 98, 197, 214, 142, 216, 201, 104, 143, 130, 76, 62, 45, 108, 141, 105, 119, 49, 59, 48, 12, 208, 68, 79, 113, 126, 61, 101, 129, 207, 10, 125, 67, 146, 22, 0, 107, 110, 189, 196, 219, 110, 97, 158, 60, 172, 67, 132, 175, 25, 31, 33, 152, 147, 132, 153, 53, 120, 113, 210, 127, 225, 19, 197, 61, 60, 89, 3, 88, 49, 154, 37, 188]
theorem unit14_0 : window 233 0 8 f14 g14 a14 b14 = true := by decide
theorem unit14_8 : window 233 8 8 f14 g14 a14 b14 = true := by decide
theorem unit14_16 : window 233 16 8 f14 g14 a14 b14 = true := by decide
theorem unit14_24 : window 233 24 8 f14 g14 a14 b14 = true := by decide
theorem unit14_32 : window 233 32 8 f14 g14 a14 b14 = true := by decide
theorem unit14_40 : window 233 40 8 f14 g14 a14 b14 = true := by decide
theorem unit14_48 : window 233 48 8 f14 g14 a14 b14 = true := by decide
theorem unit14_56 : window 233 56 8 f14 g14 a14 b14 = true := by decide
theorem unit14_64 : window 233 64 8 f14 g14 a14 b14 = true := by decide
theorem unit14_72 : window 233 72 8 f14 g14 a14 b14 = true := by decide
theorem unit14_80 : window 233 80 8 f14 g14 a14 b14 = true := by decide
theorem unit14_88 : window 233 88 8 f14 g14 a14 b14 = true := by decide
theorem unit14_96 : window 233 96 8 f14 g14 a14 b14 = true := by decide
theorem unit14_104 : window 233 104 8 f14 g14 a14 b14 = true := by decide
theorem unit14_112 : window 233 112 8 f14 g14 a14 b14 = true := by decide
theorem unit14_120 : window 233 120 8 f14 g14 a14 b14 = true := by decide
theorem unit14_128 : window 233 128 8 f14 g14 a14 b14 = true := by decide
theorem unit14_136 : window 233 136 8 f14 g14 a14 b14 = true := by decide
theorem unit14_144 : window 233 144 8 f14 g14 a14 b14 = true := by decide
theorem unit14_152 : window 233 152 8 f14 g14 a14 b14 = true := by decide
theorem unit14_160 : window 233 160 8 f14 g14 a14 b14 = true := by decide
theorem unit14_168 : window 233 168 8 f14 g14 a14 b14 = true := by decide
theorem unit14_176 : window 233 176 8 f14 g14 a14 b14 = true := by decide
theorem unit14_184 : window 233 184 8 f14 g14 a14 b14 = true := by decide
theorem unit14_192 : window 233 192 8 f14 g14 a14 b14 = true := by decide
theorem unit14_200 : window 233 200 8 f14 g14 a14 b14 = true := by decide
theorem unit14_208 : window 233 208 7 f14 g14 a14 b14 = true := by decide
end RKCert.Portable.SDIRK9FourthProductFibres
end
