module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFifthMatchedThird
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [73, 1]
def g0 : List Nat := [1]
def a0 : List Nat := []
def b0 : List Nat := [1]
theorem unit0_0 : window 271 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [122, 165, 230, 1]
def g1 : List Nat := [150, 104, 1]
def a1 : List Nat := [177, 165]
def b1 : List Nat := [6, 171, 106]
theorem unit1_0 : window 271 0 5 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [99, 35, 19, 73, 221, 219, 1]
def g2 : List Nat := [192, 238, 200, 200, 45, 1]
def a2 : List Nat := [121, 19, 232, 214, 29]
def b2 : List Nat := [59, 214, 227, 106, 160, 242]
theorem unit2_0 : window 271 0 8 f2 g2 a2 b2 = true := by decide
theorem unit2_8 : window 271 8 3 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [142, 229, 50, 78, 185, 164, 124, 269, 147, 1]
def g3 : List Nat := [67, 108, 3, 264, 231, 132, 110, 140, 1]
def a3 : List Nat := [56, 17, 171, 243, 44, 155, 119, 215]
def b3 : List Nat := [213, 222, 137, 139, 110, 5, 190, 2, 56]
theorem unit3_0 : window 271 0 8 f3 g3 a3 b3 = true := by decide
theorem unit3_8 : window 271 8 8 f3 g3 a3 b3 = true := by decide
theorem unit3_16 : window 271 16 1 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [56, 47, 157, 169, 164, 203, 179, 178, 270, 46, 80, 139, 235, 265, 236, 73, 128, 107, 143, 229, 27, 1, 90, 107, 172, 167, 220, 237, 21, 157, 109, 1]
def g4 : List Nat := [32, 196, 0, 268, 169, 71, 210, 13, 54, 251, 196, 5, 250, 255, 126, 92, 16, 88, 177, 9, 215, 112, 11, 53, 196, 120, 243, 262, 204, 177, 1]
def a4 : List Nat := [134, 119, 212, 10, 88, 229, 174, 80, 127, 126, 49, 192, 209, 258, 42, 246, 152, 85, 152, 195, 108, 194, 223, 87, 28, 93, 188, 4, 40, 158]
def b4 : List Nat := [45, 217, 220, 102, 267, 146, 176, 54, 155, 108, 37, 181, 178, 100, 62, 40, 105, 68, 142, 30, 231, 135, 114, 108, 181, 266, 24, 55, 34, 135, 113]
theorem unit4_0 : window 271 0 8 f4 g4 a4 b4 = true := by decide
theorem unit4_8 : window 271 8 8 f4 g4 a4 b4 = true := by decide
theorem unit4_16 : window 271 16 8 f4 g4 a4 b4 = true := by decide
theorem unit4_24 : window 271 24 8 f4 g4 a4 b4 = true := by decide
theorem unit4_32 : window 271 32 8 f4 g4 a4 b4 = true := by decide
theorem unit4_40 : window 271 40 8 f4 g4 a4 b4 = true := by decide
theorem unit4_48 : window 271 48 8 f4 g4 a4 b4 = true := by decide
theorem unit4_56 : window 271 56 5 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [734, 1]
def g5 : List Nat := [1]
def a5 : List Nat := []
def b5 : List Nat := [1]
theorem unit5_0 : window 1009 0 1 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [195, 937, 1]
def g6 : List Nat := [142, 1]
def a6 : List Nat := [245]
def b6 : List Nat := [971, 764]
theorem unit6_0 : window 1009 0 3 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [869, 589, 680, 402, 1]
def g7 : List Nat := [702, 382, 950, 1]
def a7 : List Nat := [84, 813, 265]
def b7 : List Nat := [550, 764, 120, 744]
theorem unit7_0 : window 1009 0 7 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [221, 765, 556, 341, 808, 556, 931, 263, 108, 615, 577, 367, 388, 833, 177, 993, 633, 369, 407, 489, 836, 524, 283, 199, 950, 953, 557, 613, 631, 814, 933, 136, 370, 14, 731, 499, 303, 939, 797, 249, 122, 847, 836, 1]
def g8 : List Nat := [492, 658, 208, 915, 589, 80, 116, 557, 232, 508, 805, 812, 960, 935, 62, 277, 580, 712, 157, 594, 420, 287, 328, 2, 34, 562, 575, 408, 605, 869, 543, 675, 181, 376, 761, 523, 349, 594, 187, 971, 192, 159, 1]
def a8 : List Nat := [226, 434, 721, 435, 53, 740, 503, 537, 235, 376, 362, 649, 255, 176, 86, 788, 96, 308, 209, 103, 101, 874, 843, 750, 914, 373, 437, 303, 657, 363, 173, 10, 813, 83, 583, 896, 680, 427, 198, 349, 607, 947]
def b8 : List Nat := [565, 917, 523, 195, 19, 700, 56, 471, 919, 967, 84, 624, 774, 888, 1005, 165, 285, 181, 888, 97, 423, 454, 165, 160, 451, 511, 252, 787, 862, 413, 842, 403, 169, 85, 235, 193, 678, 776, 799, 991, 294, 1007, 62]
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
theorem unit8_80 : window 1009 80 5 f8 g8 a8 b8 = true := by decide
end RKCert.Portable.SDIRK9ThirdFifthMatchedThird
end
