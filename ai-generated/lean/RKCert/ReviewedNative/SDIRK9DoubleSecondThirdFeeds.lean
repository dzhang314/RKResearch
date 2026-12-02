module

public import Init

/-! Coefficient receipts in a base-five additive exponent encoding for the cleared two-donor identities. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9DoubleSecondThirdFeeds

def coeff (xs : List (Nat × Int)) (k : Nat) : Int :=
  xs.foldl (fun t a => if a.1 == k then t+a.2 else t) 0
def same (xs ys : List (Nat × Int)) : Bool :=
  (xs ++ ys).all (fun a => coeff xs a.1 == coeff ys a.1)
theorem expanded0 : same [(3126, 1), (3130, 1), (626, -1), (3130, -1)] [(3126, 1), (626, -1)] = true := by decide
theorem expanded1 : same [(626, 1), (3130, 1), (626, -1), (630, -1)] [(3130, 1), (630, -1)] = true := by decide
theorem expanded2 : same [(651, 1), (3251, 1), (655, 1), (3255, 1), (651, -1), (751, -1), (3155, -1), (3255, -1)] [(3251, 1), (3155, -1), (751, -1), (655, 1)] = true := by decide
end RKCert.Portable.SDIRK9DoubleSecondThirdFeeds
end
