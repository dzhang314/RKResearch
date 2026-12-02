module

public import Init

/-! The three fixed roots and seven actual nonzero guard readings on the six-label nodal carrier. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SixthSixLabels
def hor (cs : List Nat) (x p : Nat) := cs.foldr (fun c a => (c+x*a)%p) 0
theorem guard383 : ([0, 138, 247, 239, 167, 95, 23] : List Nat).map (fun t => hor [340, 252, 124, 286, 353, 8, 1] t 383) = [340, 56, 348, 340, 311, 175, 167] ∧ ([340, 56, 348, 340, 311, 175, 167] : List Nat).all (· != 0) = true := by decide
theorem fixed383 : ([334, 188, 262] : List Nat).all (fun t => hor [340, 252, 124, 286, 353, 8, 1] t 383 == 0) = true := by decide
theorem guard1151 : ([0, 49, 1104, 74, 111, 148, 185] : List Nat).map (fun t => hor [988, 311, 347, 115, 960, 514, 1] t 1151) = [988, 180, 526, 730, 568, 846, 408] ∧ ([988, 180, 526, 730, 568, 846, 408] : List Nat).all (· != 0) = true := by decide
theorem fixed1151 : ([222, 294, 259] : List Nat).all (fun t => hor [988, 311, 347, 115, 960, 514, 1] t 1151 == 0) = true := by decide
end RKCert.Portable.SDIRK9SixthSixLabels
end
