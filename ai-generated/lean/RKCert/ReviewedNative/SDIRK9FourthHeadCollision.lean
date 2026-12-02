module

public import Init

/-! Finite quartic Bézout identities on all marked duplicate-head components.
    The original orders, marked-degree reductions and infinity estimate are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FourthHeadCollision
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def bezout (p : Nat) (a b u v : List Nat) : Bool :=
  (List.range 8).all fun x => (value a x p*value u x p+value b x p*value v x p)%p == 1
theorem fibre191_0 : bezout 191 [105, 94, 137, 110, 174] [66, 101, 105, 3, 2] [65, 123, 85, 153] [186, 3, 50, 59] = true := by decide
theorem fibre191_1 : bezout 191 [164, 112, 7, 92, 187] [172, 157, 124, 44, 188] [19, 66, 124, 79] [174, 119, 97, 22] = true := by decide
theorem fibre191_2 : bezout 191 [56, 133, 76, 171, 114] [149, 176, 8, 84, 8] [88, 180, 19, 54] [40, 86, 113, 90] = true := by decide
theorem fibre191_3 : bezout 191 [180, 153, 142, 136, 20] [16, 35, 27, 158, 68] [129, 131, 13, 97] [41, 68, 151, 140] = true := by decide
theorem fibre191_4 : bezout 191 [69, 155, 165, 27, 121] [13, 118, 89, 9, 90] [115, 5, 143, 136] [139, 44, 132, 127] = true := by decide
theorem fibre191_5 : bezout 191 [151, 110, 100, 139, 183] [63, 64, 150, 124] [75, 63, 5] [178, 89, 33, 179] = true := by decide
theorem fibre233_0 : bezout 233 [193, 26, 110, 128, 177] [173, 126, 118, 72, 119] [181, 106, 24, 143] [23, 25, 110, 81] = true := by decide
theorem fibre233_1 : bezout 233 [74, 22, 197, 120, 52] [42, 223, 80, 102, 96] [209, 68, 103, 169] [181, 69, 133, 190] = true := by decide
theorem fibre233_2 : bezout 233 [62, 93, 76, 92, 201] [85, 213, 118, 201, 117] [137, 74, 110, 30] [81, 29, 211, 56] = true := by decide
theorem fibre233_3 : bezout 233 [41, 15, 31, 36, 186] [60, 225, 18, 8, 158] [20, 171, 154, 118] [231, 107, 8, 41] = true := by decide
theorem fibre233_4 : bezout 233 [106, 232, 188, 120, 210] [143, 220, 224, 71, 213] [72, 228, 215, 159] [222, 158, 92, 155] = true := by decide
theorem fibre233_5 : bezout 233 [91, 215, 203, 173, 19] [208, 231, 82, 86, 118] [188, 225, 216, 210] [181, 82, 119, 136] = true := by decide
end RKCert.Portable.SDIRK9FourthHeadCollision
end
