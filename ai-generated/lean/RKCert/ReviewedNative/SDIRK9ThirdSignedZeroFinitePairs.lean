module

public import Init

/-! The diagonal places and the third-singleton collision-hull values are checked here.
    The valued-field and constructibility arguments are written source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedZeroFinitePairs
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a + v*x)%p) 0
def D233 : List Nat := [1, 194, 135, 200, 35, 216, 3, 197, 121]
def dD233 : List Nat := [194, 37, 134, 140, 148, 18, 214, 36]
def a233 : List Nat := [136, 49, 202, 221, 98, 33, 180, 157]
theorem base233 : value D233 85 233 = 0 ∧ value dD233 85 233 * 110 % 233 = 1 := by decide
theorem donor233 : (86*86 % 233 : Nat) = (2*86+1) % 233 ∧ ((2*86-2)*196) % 233 = 1 := by decide
theorem hull233 : value a233 85 233 * 23 % 233 = 1 := by decide
def D1009 : List Nat := [7, 992, 323, 25, 540, 857, 945, 426, 199]
def dD1009 : List Nat := [992, 646, 75, 142, 249, 625, 964, 583]
def a1009 : List Nat := [506, 98, 364, 195, 514, 495, 669, 343]
theorem base1009 : value D1009 277 1009 = 0 ∧ value dD1009 277 1009 * 318 % 1009 = 1 := by decide
theorem donor1009 : (440*440 % 1009 : Nat) = (2*440+1) % 1009 ∧ ((2*440-2)*362) % 1009 = 1 := by decide
theorem hull1009 : value a1009 277 1009 * 762 % 1009 = 1 := by decide
theorem degrees : ((2*2+3, 3*2+2, (7+8)*(10+10)) : Nat × Nat × Nat) = (7,8,300) := by decide
end RKCert.Portable.SDIRK9ThirdSignedZeroFinitePairs
end
