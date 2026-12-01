module

public import Init.Grind

/-! Finite characteristic-zero rank accounting and the original physical pivot identities. -/
namespace RKCert.Portable.SDIRK9BilateralPureRanks

public theorem ranks (t u : Nat) (ht : 2 ≤ t) (hu : 2 ≤ u) (h : 8+t+u ≤ 13) :
    (t = 2 ∧ u = 2) ∨ (t = 2 ∧ u = 3) ∨ (t = 3 ∧ u = 2) := by omega

public theorem silentDimension (t v : Nat) (h : v + 8 + t ≤ 13) (k : t = 3) : v < t := by omega

public theorem sinkScalar (a y z : Int) :
    y*(a*z)-a*(y*z)-a*(a*z) = -a^2*z := by grind

public theorem departureBeta (g h : Int) :
    g^2*h*(2*(g*(g+h)+g*h)-(g+h)^2) = (g^2+2*g*h-h^2)*h*g^2 := by grind

public theorem departureCubic (g h : Int) :
    2*(g*(g+h)^2+g^2*h) = g*(g*(g+h)+g*h)+g^2*h+(g+h)*(g*(g+h)+g*h) := by grind

end RKCert.Portable.SDIRK9BilateralPureRanks
