module

public import Init

/-! True sixth-stage noncontact at the noncubic star opening. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticNoncubicStarSixthNoncontact
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (1<f.length ∧ f.length≤16 ∧ h.length<f.length ∧ u.length<f.length ∧ v.length<f.length ∧ a.length≤32) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (32*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
def primary0f : List Nat := [549, 36, 1]
def primary0h : List Nat := [543, 18]
def primary0u : List Nat := [918]
def primary0v : List Nat := [191, 926]
def primary0a : List Nat := [622, 552, 18]
theorem primary0Empty : gate 977 primary0f primary0h primary0u primary0v primary0a = true := by decide
def primary1f : List Nat := [549, 36, 1]
def primary1h : List Nat := [75, 245]
def primary1u : List Nat := [151]
def primary1v : List Nat := [510, 450]
def primary1a : List Nat := [124, 168, 113]
theorem primary1Empty : gate 977 primary1f primary1h primary1u primary1v primary1a = true := by decide
def primary2f : List Nat := [549, 36, 1]
def primary2h : List Nat := [107, 634]
def primary2u : List Nat := [354]
def primary2v : List Nat := [229, 58]
def primary2a : List Nat := [224, 168, 38]
theorem primary2Empty : gate 977 primary2f primary2h primary2u primary2v primary2a = true := by decide
def control0f : List Nat := [2580, 726, 1]
def control0h : List Nat := [1128, 1142]
def control0u : List Nat := [2428]
def control0v : List Nat := [2582, 1351]
def control0a : List Nat := [3385, 2300, 570]
theorem control0Empty : gate 2711 control0f control0h control0u control0v control0a = true := by decide
def control1f : List Nat := [2580, 726, 1]
def control1h : List Nat := [2113, 1954]
def control1u : List Nat := [476]
def control1v : List Nat := [272, 1648]
def control1a : List Nat := [665, 1608, 1188]
theorem control1Empty : gate 2711 control1f control1h control1u control1v control1a = true := by decide
def control2f : List Nat := [2580, 726, 1]
def control2h : List Nat := [534, 2012]
def control2u : List Nat := [695]
def control2v : List Nat := [1460, 1149]
def control2a : List Nat := [949, 1496, 853]
theorem control2Empty : gate 2711 control2f control2h control2u control2v control2a = true := by decide
end RKCert.Portable.SDIRK8GenuineMixedQuinticNoncubicStarSixthNoncontact
end
