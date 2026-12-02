module

public import Init

/-! Complete residue coprimality/endpoints for the k=3 two-anchor obstruction. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdDirtyFourth
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def bez (p : Nat) (f g a b : List Nat) : Bool :=
  (List.range 6).all fun x => (value f x p*value a x p+value g x p*value b x p)%p == 1
theorem co191_0 : bez 191 [126, 34] [128, 96, 190, 32] [78, 150, 54] [62] = true := by decide
theorem co191_1 : bez 191 [2, 17, 2, 28] [128, 96, 190, 32] [72, 168, 14] [72, 89, 131] = true := by decide
theorem end191_0 : value [126, 34] 11 191 = 118 := by decide
theorem end191_1 : value [2, 17, 2, 28] 32 191 = 51 := by decide
theorem end191_2 : value [2, 17, 2, 28] 11 191 = 72 := by decide
theorem co233_0 : bez 233 [64, 64] [156, 117, 232, 39] [159, 145, 179] [232] = true := by decide
theorem co233_1 : bez 233 [167, 67, 51, 38] [156, 117, 232, 39] [112, 211, 210] [22, 180, 118] = true := by decide
theorem end233_0 : value [64, 64] 12 233 = 133 := by decide
theorem end233_1 : value [167, 67, 51, 38] 105 233 = 74 := by decide
theorem end233_2 : value [167, 67, 51, 38] 12 233 = 118 := by decide
end RKCert.Portable.SDIRK9ThirdDirtyFourth
end
