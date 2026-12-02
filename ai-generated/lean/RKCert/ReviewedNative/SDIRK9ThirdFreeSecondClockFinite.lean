module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFreeSecondClockFinite
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [182, 156, 1]
def g0 : List Nat := [230, 1]
def a0 : List Nat := [99]
def b0 : List Nat := [103, 134]
theorem unit0_0 : window 233 0 3 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [2, 183, 84, 142, 191, 206, 1]
def g1 : List Nat := [50, 37, 229, 91, 95, 1]
def a1 : List Nat := [223, 95, 192, 210, 122]
def b1 : List Nat := [61, 216, 61, 44, 228, 111]
theorem unit1_0 : window 233 0 8 f1 g1 a1 b1 = true := by decide
theorem unit1_8 : window 233 8 3 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [77, 52, 197, 154, 72, 203, 57, 102, 1]
def g2 : List Nat := [201, 84, 188, 196, 48, 229, 232, 1]
def a2 : List Nat := [133, 72, 150, 164, 173, 18, 209]
def b2 : List Nat := [87, 210, 182, 107, 104, 45, 124, 24]
theorem unit2_0 : window 233 0 8 f2 g2 a2 b2 = true := by decide
theorem unit2_8 : window 233 8 7 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [211, 209, 203, 127, 209, 176, 64, 76, 118, 202, 23, 45, 96, 18, 115, 69, 1]
def g3 : List Nat := [113, 72, 110, 48, 220, 69, 150, 140, 98, 65, 186, 93, 67, 139, 130, 1]
def a3 : List Nat := [174, 167, 142, 57, 95, 11, 222, 69, 130, 196, 50, 146, 135, 176, 87]
def b3 : List Nat := [71, 183, 37, 19, 37, 187, 4, 34, 101, 173, 219, 76, 109, 110, 5, 146]
theorem unit3_0 : window 233 0 8 f3 g3 a3 b3 = true := by decide
theorem unit3_8 : window 233 8 8 f3 g3 a3 b3 = true := by decide
theorem unit3_16 : window 233 16 8 f3 g3 a3 b3 = true := by decide
theorem unit3_24 : window 233 24 7 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [79, 84, 94, 5, 93, 127, 135, 172, 27, 23, 180, 6, 1, 174, 71, 98, 147, 187, 164, 120, 49, 157, 73, 13, 79, 222, 141, 189, 1]
def g4 : List Nat := [139, 142, 120, 177, 117, 59, 221, 22, 26, 163, 186, 174, 154, 46, 121, 204, 119, 28, 194, 131, 172, 173, 211, 120, 221, 26, 70, 1]
def a4 : List Nat := [86, 144, 86, 214, 178, 15, 14, 72, 32, 210, 129, 186, 48, 108, 176, 45, 86, 230, 108, 208, 188, 22, 79, 24, 106, 114, 65]
def b4 : List Nat := [45, 132, 172, 202, 226, 203, 70, 79, 184, 104, 57, 229, 229, 21, 24, 35, 41, 129, 178, 148, 34, 50, 205, 78, 69, 14, 73, 168]
theorem unit4_0 : window 233 0 8 f4 g4 a4 b4 = true := by decide
theorem unit4_8 : window 233 8 8 f4 g4 a4 b4 = true := by decide
theorem unit4_16 : window 233 16 8 f4 g4 a4 b4 = true := by decide
theorem unit4_24 : window 233 24 8 f4 g4 a4 b4 = true := by decide
theorem unit4_32 : window 233 32 8 f4 g4 a4 b4 = true := by decide
theorem unit4_40 : window 233 40 8 f4 g4 a4 b4 = true := by decide
theorem unit4_48 : window 233 48 7 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [521, 1]
def g5 : List Nat := [1]
def a5 : List Nat := []
def b5 : List Nat := [1]
theorem unit5_0 : window 1009 0 1 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [652, 1]
def g6 : List Nat := [1]
def a6 : List Nat := []
def b6 : List Nat := [1]
theorem unit6_0 : window 1009 0 1 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [921, 426, 834, 321, 214, 380, 790, 190, 394, 1]
def g7 : List Nat := [295, 630, 535, 60, 618, 397, 102, 284, 1]
def a7 : List Nat := [654, 193, 559, 490, 651, 720, 488, 457]
def b7 : List Nat := [650, 581, 880, 489, 517, 297, 569, 701, 552]
theorem unit7_0 : window 1009 0 8 f7 g7 a7 b7 = true := by decide
theorem unit7_8 : window 1009 8 8 f7 g7 a7 b7 = true := by decide
theorem unit7_16 : window 1009 16 1 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [709, 286, 336, 676, 389, 635, 28, 541, 938, 103, 439, 619, 655, 796, 96, 631, 325, 70, 467, 1000, 776, 780, 861, 511, 624, 948, 142, 225, 130, 917, 6, 145, 655, 724, 944, 150, 895, 706, 51, 129, 974, 510, 184, 4, 979, 882, 863, 70, 6, 1]
def g8 : List Nat := [171, 829, 397, 256, 846, 414, 402, 608, 788, 588, 726, 416, 889, 66, 866, 32, 29, 983, 625, 638, 792, 229, 509, 494, 917, 212, 537, 281, 854, 282, 29, 18, 315, 516, 542, 709, 649, 51, 114, 579, 205, 140, 254, 611, 617, 698, 189, 639, 1]
def a8 : List Nat := [463, 197, 628, 752, 497, 816, 377, 598, 45, 794, 914, 781, 401, 778, 553, 85, 935, 916, 592, 692, 456, 664, 26, 322, 561, 247, 962, 9, 520, 978, 677, 342, 667, 569, 655, 544, 170, 877, 561, 286, 51, 688, 627, 712, 846, 187, 706, 682]
def b8 : List Nat := [948, 221, 579, 806, 850, 387, 819, 914, 586, 83, 633, 282, 31, 764, 94, 940, 955, 525, 911, 836, 496, 246, 877, 371, 118, 701, 51, 607, 268, 951, 281, 779, 658, 644, 953, 729, 521, 647, 651, 747, 398, 458, 168, 373, 674, 427, 628, 157, 327]
theorem unit8_0 : window 1009 0 8 f8 g8 a8 b8 = true := by decide
theorem unit8_8 : window 1009 8 8 f8 g8 a8 b8 = true := by decide
theorem unit8_16 : window 1009 16 8 f8 g8 a8 b8 = true := by decide
theorem unit8_24 : window 1009 24 8 f8 g8 a8 b8 = true := by decide
theorem unit8_32 : window 1009 32 8 f8 g8 a8 b8 = true := by decide
theorem unit8_40 : window 1009 40 8 f8 g8 a8 b8 = true := by decide
theorem unit8_48 : window 1009 48 8 f8 g8 a8 b8 = true := by decide
theorem unit8_56 : window 1009 56 8 f8 g8 a8 b8 = true := by decide
theorem unit8_64 : window 1009 64 8 f8 g8 a8 b8 = true := by decide
theorem unit8_72 : window 1009 72 8 f8 g8 a8 b8 = true := by decide
theorem unit8_80 : window 1009 80 8 f8 g8 a8 b8 = true := by decide
theorem unit8_88 : window 1009 88 8 f8 g8 a8 b8 = true := by decide
theorem unit8_96 : window 1009 96 1 f8 g8 a8 b8 = true := by decide
end RKCert.Portable.SDIRK9ThirdFreeSecondClockFinite
end
