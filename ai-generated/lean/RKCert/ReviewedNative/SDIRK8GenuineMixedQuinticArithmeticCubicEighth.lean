module

public import Init

/-! Two original degree-twelve paired-product obstructions, without a terminal-derivative hypothesis. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticArithmeticCubicEighth
def radix : Nat := 1 <<< 64
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f g a b t : List Nat) : Bool :=
  decide (f.length = 13 ∧ g.length = 13 ∧ 0 < f.getLast! ∧ 0 < g.getLast! ∧ a.length ≤ 12 ∧ b.length ≤ 12 ∧ t.length ≤ 25) &&
  [f,g,a,b].all (fun z => z.all (fun k => decide (k < p))) &&
  t.all (fun k => decide (1+p*k < radix)) &&
  decide (25*(p-1)^2 < radix) &&
  pack f * pack a + pack g * pack b == 1+p*pack t
def firstf : List Nat := [796, 646, 1104, 1043, 2, 659, 179, 29, 338, 112, 373, 626, 730]
def firstg : List Nat := [52, 1050, 317, 1065, 616, 295, 1078, 788, 126, 299, 131, 51, 687]
def firsta : List Nat := [119, 374, 43, 1025, 335, 848, 1081, 858, 398, 1043, 994, 474]
def firstb : List Nat := [241, 1044, 37, 4, 133, 781, 72, 520, 1020, 291, 1013, 931]
def firstt : List Nat := [95, 604, 1401, 1778, 2347, 2730, 4053, 4064, 5415, 5132, 4921, 6879, 6347, 5620, 5345, 4188, 3499, 4321, 2745, 2129, 2209, 1713, 1564, 873]
theorem firstEmpty : gate 1129 firstf firstg firsta firstb firstt = true := by decide
def secondf : List Nat := [1328, 1187, 117, 15, 184, 1271, 233, 1761, 631, 820, 1708, 985, 183]
def secondg : List Nat := [1617, 855, 692, 1311, 296, 1010, 737, 946, 1750, 147, 714, 621, 1210]
def seconda : List Nat := [1606, 236, 462, 280, 293, 1499, 1420, 1640, 1540, 434, 702, 1210]
def secondb : List Nat := [657, 784, 661, 531, 1744, 276, 945, 255, 1177, 1089, 1524, 1600]
def secondt : List Nat := [1792, 2271, 1837, 2131, 3381, 4784, 5385, 7452, 7120, 7920, 9108, 10707, 10595, 8643, 8838, 8673, 9849, 7477, 7806, 4901, 3547, 3502, 2332, 1210]
theorem secondEmpty : gate 1783 secondf secondg seconda secondb secondt = true := by decide
end RKCert.Portable.SDIRK8GenuineMixedQuinticArithmeticCubicEighth
end
