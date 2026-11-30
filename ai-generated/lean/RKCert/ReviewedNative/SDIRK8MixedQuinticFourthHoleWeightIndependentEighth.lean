module

public import Init

/-! Whole true fourth and 64 terminal fibers, with the deflated ordinary quintic cofactor. -/
public section
namespace RKCert.Portable.SDIRK8MixedQuinticFourthHoleWeightIndependentEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=4 ∧ h.length≤3 ∧ u.length≤3 ∧ v.length≤3 ∧ a.length≤7) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (10*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
def arithmeticMainf : List Nat := [624, 289, 56, 1]
def arithmeticMainh : List Nat := [287, 10, 23]
def arithmeticMainu : List Nat := [372, 221]
def arithmeticMainv : List Nat := [876, 325, 349]
def arithmeticMaina : List Nat := [469, 337, 202, 23, 8]
theorem arithmeticMainDeflatedCofactor : gate 1031 arithmeticMainf arithmeticMainh arithmeticMainu arithmeticMainv arithmeticMaina = true := by decide
def starMainf : List Nat := [1025, 18, 1022, 1]
def starMainh : List Nat := [1004, 27, 511]
def starMainu : List Nat := [344, 945]
def starMainv : List Nat := [229, 592, 210]
def starMaina : List Nat := [565, 1528, 691, 1236, 105]
theorem starMainDeflatedCofactor : gate 1031 starMainf starMainh starMainu starMainv starMaina = true := by decide
def arithmeticControlf : List Nat := [218, 1219, 170, 1]
def arithmeticControlh : List Nat := [898, 479, 884]
def arithmeticControlu : List Nat := [1593, 1210]
def arithmeticControlv : List Nat := [612, 698, 1350]
def arithmeticControla : List Nat := [503, 1753, 2150, 825, 670]
theorem arithmeticControlDeflatedCofactor : gate 1783 arithmeticControlf arithmeticControlh arithmeticControlu arithmeticControlv arithmeticControla = true := by decide
def starControlf : List Nat := [1777, 18, 1774, 1]
def starControlh : List Nat := [605, 1051, 238]
def starControlu : List Nat := [66, 686]
def starControlv : List Nat := [873, 1568, 102]
def starControla : List Nat := [362, 1731, 1148, 952, 14]
theorem starControlDeflatedCofactor : gate 1783 starControlf starControlh starControlu starControlv starControla = true := by decide
end RKCert.Portable.SDIRK8MixedQuinticFourthHoleWeightIndependentEighth
end
