module

public import Init

/-! Actual cubic leading, clean/dirty-zero, earlier-collision and complete split receipts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FreeFifthProduct
def hor (cs : List Nat) (h p : Nat) : Nat := cs.foldr (fun c v => (c+h*v)%p) 0
theorem guards263 : ([164, 2, 85, 115, 207, 239, 240, 143, 66, 111] : List Nat).all (fun v => v%263 != 0) = true := by decide
theorem guards457 : ([453, 295, 360, 129, 199, 267, 125, 87, 368, 317] : List Nat).all (fun v => v%457 != 0) = true := by decide
theorem guards1663 : ([390, 1250, 111, 1000, 119, 1136, 983, 371, 1082, 1639] : List Nat).all (fun v => v%1663 != 0) = true := by decide
theorem roots1663 : ([167, 947, 1381] : List Nat).all (fun h => hor [932, 563, 12, 1639] h 1663 == 0) = true := by decide
theorem guards4073 : ([3984, 2713, 3083, 3801, 3360, 1985, 1439, 3232, 3158, 2291] : List Nat).all (fun v => v%4073 != 0) = true := by decide
theorem roots4073 : ([1944, 2507, 3740] : List Nat).all (fun h => hor [4062, 2123, 2803, 2291] h 4073 == 0) = true := by decide
end RKCert.Portable.SDIRK9FreeFifthProduct
end
