module

public import Init

/-! Finite quartic Bézout identities on all marked duplicate-head components.
    The original orders, marked-degree reductions and infinity estimate are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9EarlyClockCollision
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def bezout (p : Nat) (a b u v : List Nat) : Bool :=
  (List.range 8).all fun x => (value a x p*value u x p+value b x p*value v x p)%p == 1
theorem fibre191_0 : bezout 191 [15, 69, 5, 85, 3] [190, 83, 5, 163, 182] [5, 65, 50, 101] [74, 13, 24, 161] = true := by decide
theorem fibre191_1 : bezout 191 [146, 123, 24, 20, 92] [80, 92, 90, 189, 137] [181, 12, 163, 23] [183, 17, 6, 117] = true := by decide
theorem fibre191_2 : bezout 191 [58, 65, 133, 50, 68] [17, 27, 67, 178, 52] [18, 28, 61, 2] [51, 58, 116, 159] = true := by decide
theorem fibre191_3 : bezout 191 [164, 30, 184, 52, 79] [137, 179, 79, 8, 143] [145, 150, 159, 61] [168, 138, 186, 176] = true := by decide
theorem fibre191_4 : bezout 191 [39, 140, 116, 131, 59] [88, 26, 94, 181, 178] [96, 15, 90, 49] [168, 84, 122, 2] = true := by decide
theorem fibre191_5 : bezout 191 [109, 22, 0, 164, 60] [78, 10, 68, 188, 96] [24, 57, 133, 9] [13, 27, 11, 66] = true := by decide
theorem fibre233_0 : bezout 233 [137, 18, 187, 31, 128] [132, 149, 98, 105, 64] [136, 167, 227, 140] [196, 37, 156, 186] = true := by decide
theorem fibre233_1 : bezout 233 [161, 106, 94, 1, 92] [226, 213, 29, 38, 74] [161, 227, 117, 43] [108, 194, 195, 41] = true := by decide
theorem fibre233_2 : bezout 233 [88, 64, 122, 231, 211] [115, 191, 13, 163, 103] [113, 115, 146, 171] [27, 94, 149, 32] = true := by decide
theorem fibre233_3 : bezout 233 [124, 204, 74, 11, 199] [77, 214, 172, 135, 209] [164, 73, 175, 53] [96, 213, 104, 22] = true := by decide
theorem fibre233_4 : bezout 233 [99, 203, 94, 44, 175] [230, 23, 62, 210, 147] [43, 230, 38, 164] [176, 199, 183, 182] = true := by decide
theorem fibre233_5 : bezout 233 [72, 160, 121, 20, 230] [27, 195, 184, 10, 114] [125, 189, 231, 158] [219, 30, 42, 90] = true := by decide
end RKCert.Portable.SDIRK9EarlyClockCollision
end
