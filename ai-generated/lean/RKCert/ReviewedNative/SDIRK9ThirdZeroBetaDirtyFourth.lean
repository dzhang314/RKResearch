module

public import Init

/-! Finite polynomial Bézout identities and endpoint guards for the two free second anchors. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdZeroBetaDirtyFourth
def val (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def bez (p : Nat) (f g a b : List Nat) : Bool :=
  (List.range 8).all fun x => (val f x p * val a x p + val g x p * val b x p)%p == 1
theorem coprime191_0 : bez 191 [147, 162, 69, 174, 1] [2, 17, 2, 28] [184, 133, 146] [133, 166, 18, 63] = true := by decide
theorem coprime191_1 : bez 191 [147, 162, 69, 174, 1] [7, 183, 134, 71, 128] [39, 128, 69, 149] [27, 42, 138, 63] = true := by decide
theorem coprime191_2 : bez 191 [147, 162, 69, 174, 1] [182, 66, 54] [143, 58] [86, 141, 125, 6] = true := by decide
theorem endpoint191 : val [2, 17, 2, 28] 32 191 = 51 := by decide
theorem coprime233_0 : bez 233 [185, 201, 75, 215, 1] [167, 67, 51, 38] [107, 150, 153] [194, 156, 87, 137] = true := by decide
theorem coprime233_1 : bez 233 [185, 201, 75, 215, 1] [65, 189, 13, 224, 99] [25, 186, 56, 15] [83, 170, 52, 134] = true := by decide
theorem coprime233_2 : bez 233 [185, 201, 75, 215, 1] [209, 29, 86] [143, 133] [112, 67, 14, 12] = true := by decide
theorem endpoint233 : val [167, 67, 51, 38] 105 233 = 74 := by decide
end RKCert.Portable.SDIRK9ThirdZeroBetaDirtyFourth
end
