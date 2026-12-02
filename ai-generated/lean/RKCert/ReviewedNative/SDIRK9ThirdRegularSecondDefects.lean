module

public import Init

/-! Independent finite-field exact polynomial Bezout replays for the two complete norms and the equal-defect scalar. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdRegularSecondDefects
def val (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def check (p x : Nat) (f g a b : List Nat) : Bool :=
  (val f x p * val a x p + val g x p * val b x p)%p == 1
def f0 : List Nat := [1, 194, 135, 200, 35, 216, 3, 197, 121]
def g0 : List Nat := [7, 36, 19, 73, 15, 50, 176, 19, 141, 215, 76, 2, 175, 188, 83, 39, 76, 39, 111, 82, 134, 229]
def a0 : List Nat := [204, 151, 25, 47, 198, 55, 226, 115, 112, 56, 167, 30, 180, 8, 15, 223, 175, 135, 189, 136, 127]
def b0 : List Nat := [204, 199, 186, 150, 15, 100, 112, 172]
theorem unit0_0 : (List.range 4).all (fun k => check 233 (k+0) f0 g0 a0 b0) = true := by decide
theorem unit0_4 : (List.range 4).all (fun k => check 233 (k+4) f0 g0 a0 b0) = true := by decide
theorem unit0_8 : (List.range 4).all (fun k => check 233 (k+8) f0 g0 a0 b0) = true := by decide
theorem unit0_12 : (List.range 4).all (fun k => check 233 (k+12) f0 g0 a0 b0) = true := by decide
theorem unit0_16 : (List.range 4).all (fun k => check 233 (k+16) f0 g0 a0 b0) = true := by decide
theorem unit0_20 : (List.range 4).all (fun k => check 233 (k+20) f0 g0 a0 b0) = true := by decide
theorem unit0_24 : (List.range 4).all (fun k => check 233 (k+24) f0 g0 a0 b0) = true := by decide
theorem unit0_28 : (List.range 1).all (fun k => check 233 (k+28) f0 g0 a0 b0) = true := by decide
def f1 : List Nat := [1, 194, 135, 200, 35, 216, 3, 197, 121]
def g1 : List Nat := [164, 96, 79, 102, 84, 184, 51, 218, 100, 56, 79, 221, 69, 167, 98, 81, 29, 12, 129, 57, 49, 186, 40, 57, 112]
def a1 : List Nat := [131, 208, 187, 105, 175, 148, 6, 204, 172, 79, 150, 51, 110, 117, 192, 155, 91, 38, 160, 144, 72, 70, 81, 20]
def b1 : List Nat := [218, 185, 71, 201, 75, 35, 19, 20]
theorem unit1_0 : (List.range 4).all (fun k => check 233 (k+0) f1 g1 a1 b1) = true := by decide
theorem unit1_4 : (List.range 4).all (fun k => check 233 (k+4) f1 g1 a1 b1) = true := by decide
theorem unit1_8 : (List.range 4).all (fun k => check 233 (k+8) f1 g1 a1 b1) = true := by decide
theorem unit1_12 : (List.range 4).all (fun k => check 233 (k+12) f1 g1 a1 b1) = true := by decide
theorem unit1_16 : (List.range 4).all (fun k => check 233 (k+16) f1 g1 a1 b1) = true := by decide
theorem unit1_20 : (List.range 4).all (fun k => check 233 (k+20) f1 g1 a1 b1) = true := by decide
theorem unit1_24 : (List.range 4).all (fun k => check 233 (k+24) f1 g1 a1 b1) = true := by decide
theorem unit1_28 : (List.range 4).all (fun k => check 233 (k+28) f1 g1 a1 b1) = true := by decide
def f2 : List Nat := [1, 194, 135, 200, 35, 216, 3, 197, 121]
def g2 : List Nat := [111, 162, 107, 207, 188, 125, 54]
def a2 : List Nat := [15, 110, 39, 24, 228, 95]
def b2 : List Nat := [172, 108, 1, 12, 223, 166, 145, 128]
theorem unit2_0 : (List.range 4).all (fun k => check 233 (k+0) f2 g2 a2 b2) = true := by decide
theorem unit2_4 : (List.range 4).all (fun k => check 233 (k+4) f2 g2 a2 b2) = true := by decide
theorem unit2_8 : (List.range 4).all (fun k => check 233 (k+8) f2 g2 a2 b2) = true := by decide
theorem unit2_12 : (List.range 2).all (fun k => check 233 (k+12) f2 g2 a2 b2) = true := by decide
def f3 : List Nat := [7, 992, 323, 25, 540, 857, 945, 426, 199]
def g3 : List Nat := [375, 800, 543, 169, 350, 551, 844, 409, 830, 800, 204, 479, 180, 332, 544, 355, 825, 624, 920, 964, 93, 670]
def a3 : List Nat := [168, 828, 822, 775, 337, 928, 434, 797, 582, 653, 787, 730, 766, 642, 633, 815, 9, 121, 430, 918, 332]
def b3 : List Nat := [535, 963, 366, 423, 842, 232, 489, 55]
theorem unit3_0 : (List.range 4).all (fun k => check 1009 (k+0) f3 g3 a3 b3) = true := by decide
theorem unit3_4 : (List.range 4).all (fun k => check 1009 (k+4) f3 g3 a3 b3) = true := by decide
theorem unit3_8 : (List.range 4).all (fun k => check 1009 (k+8) f3 g3 a3 b3) = true := by decide
theorem unit3_12 : (List.range 4).all (fun k => check 1009 (k+12) f3 g3 a3 b3) = true := by decide
theorem unit3_16 : (List.range 4).all (fun k => check 1009 (k+16) f3 g3 a3 b3) = true := by decide
theorem unit3_20 : (List.range 4).all (fun k => check 1009 (k+20) f3 g3 a3 b3) = true := by decide
theorem unit3_24 : (List.range 4).all (fun k => check 1009 (k+24) f3 g3 a3 b3) = true := by decide
theorem unit3_28 : (List.range 1).all (fun k => check 1009 (k+28) f3 g3 a3 b3) = true := by decide
def f4 : List Nat := [7, 992, 323, 25, 540, 857, 945, 426, 199]
def g4 : List Nat := [999, 726, 170, 242, 528, 893, 784, 886, 68, 811, 652, 412, 90, 835, 357, 511, 659, 306, 895, 292, 456, 145, 323, 498, 400]
def a4 : List Nat := [212, 816, 684, 1001, 156, 815, 10, 349, 462, 192, 630, 389, 895, 729, 984, 260, 448, 582, 649, 652, 146, 16, 56, 494]
def b4 : List Nat := [451, 60, 2, 263, 991, 865, 180, 849]
theorem unit4_0 : (List.range 4).all (fun k => check 1009 (k+0) f4 g4 a4 b4) = true := by decide
theorem unit4_4 : (List.range 4).all (fun k => check 1009 (k+4) f4 g4 a4 b4) = true := by decide
theorem unit4_8 : (List.range 4).all (fun k => check 1009 (k+8) f4 g4 a4 b4) = true := by decide
theorem unit4_12 : (List.range 4).all (fun k => check 1009 (k+12) f4 g4 a4 b4) = true := by decide
theorem unit4_16 : (List.range 4).all (fun k => check 1009 (k+16) f4 g4 a4 b4) = true := by decide
theorem unit4_20 : (List.range 4).all (fun k => check 1009 (k+20) f4 g4 a4 b4) = true := by decide
theorem unit4_24 : (List.range 4).all (fun k => check 1009 (k+24) f4 g4 a4 b4) = true := by decide
theorem unit4_28 : (List.range 4).all (fun k => check 1009 (k+28) f4 g4 a4 b4) = true := by decide
def f5 : List Nat := [7, 992, 323, 25, 540, 857, 945, 426, 199]
def g5 : List Nat := [961, 719, 752, 795, 654, 767, 121]
def a5 : List Nat := [111, 939, 760, 969, 831, 877]
def b5 : List Nat := [857, 49, 34, 867, 581, 675, 708, 584]
theorem unit5_0 : (List.range 4).all (fun k => check 1009 (k+0) f5 g5 a5 b5) = true := by decide
theorem unit5_4 : (List.range 4).all (fun k => check 1009 (k+4) f5 g5 a5 b5) = true := by decide
theorem unit5_8 : (List.range 4).all (fun k => check 1009 (k+8) f5 g5 a5 b5) = true := by decide
theorem unit5_12 : (List.range 2).all (fun k => check 1009 (k+12) f5 g5 a5 b5) = true := by decide
end RKCert.Portable.SDIRK9ThirdRegularSecondDefects
end
