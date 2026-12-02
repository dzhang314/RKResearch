module

public import Init

/-! Finite checks for the two full-degree slope/no-common-root specializations. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdRegularOneParameter
def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun c s => (c+x*s)%p) 0
def unitP (p x : Nat) (u v a b : List Nat) : Bool := (hor u x p*hor a x p+hor v x p*hor b x p)%p == 1
theorem unit103 : (List.range 5).all (fun j => unitP 103 j [82, 73, 54, 102] [60, 87, 59] [80, 75] [16, 7, 10]) = true := by decide
theorem unit331 : (List.range 5).all (fun j => unitP 331 j [179, 324, 110, 330] [70, 216, 49] [301, 129] [72, 263, 158]) = true := by decide
end RKCert.Portable.SDIRK9ThirdRegularOneParameter
end
