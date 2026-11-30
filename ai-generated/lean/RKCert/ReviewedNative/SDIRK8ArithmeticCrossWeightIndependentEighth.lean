module

public import Init

/-! True arithmetic-head fifth-cross-zero seam, genuine quiet eighth; no equality of original rear weights. -/
public section
namespace RKCert.Portable.SDIRK8ArithmeticCrossWeightIndependentEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide ((f.length=3 ∨ f.length=5) ∧ h.length≤4 ∧ u.length≤4 ∧ v.length≤4 ∧ a.length≤9) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (12*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
def field2Controlf : List Nat := [2, 65517, 1]
def field2Controlh : List Nat := [38815, 26325]
def field2Controlu : List Nat := [45487]
def field2Controlv : List Nat := [45031, 41867]
def field2Controla : List Nat := [26678, 88379, 16822]
theorem field2ControlLiteralFifth : gate 65521 field2Controlf field2Controlh field2Controlu field2Controlv field2Controla = true := by decide
def field4Controlf : List Nat := [53903, 53970, 46282, 65509, 1]
def field4Controlh : List Nat := [19346, 29932, 64186, 38277]
def field4Controlu : List Nat := [18210, 47588, 28622]
def field4Controlv : List Nat := [40025, 21675, 18473, 35205]
def field4Controla : List Nat := [26799, 78834, 130174, 138847, 114639, 73897, 20567]
theorem field4ControlLiteralFifth : gate 65521 field4Controlf field4Controlh field4Controlu field4Controlv field4Controla = true := by decide
def field2Mainf : List Nat := [2, 65533, 1]
def field2Mainh : List Nat := [12425, 3093]
def field2Mainu : List Nat := [25144]
def field2Mainv : List Nat := [50110, 32326]
def field2Maina : List Nat := [9501, 33636, 1526]
theorem field2MainLiteralFifth : gate 65537 field2Mainf field2Mainh field2Mainu field2Mainv field2Maina = true := by decide
def field4Mainf : List Nat := [15365, 15432, 3887, 65525, 1]
def field4Mainh : List Nat := [18539, 8576, 1711, 59017]
def field4Mainu : List Nat := [32336, 48514, 9282]
def field4Mainv : List Nat := [55246, 31913, 19634, 58844]
def field4Maina : List Nat := [23209, 35245, 26690, 107191, 86007, 28498, 52990]
theorem field4MainLiteralFifth : gate 65537 field4Mainf field4Mainh field4Mainu field4Mainv field4Maina = true := by decide
end RKCert.Portable.SDIRK8ArithmeticCrossWeightIndependentEighth
end
