module

public import Init

/-! Two original-field triangular stages, full rank and grade-eight mixed determinant for the zero-adjacent quintic. -/
public section
namespace RKCert.Portable.SDIRK8QuinticZeroAdjacentWeightIndependentEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=10 ∧ h.length≤9 ∧ u.length≤9 ∧ v.length≤9 ∧ a.length≤19) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (22*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
def arithmeticMainf : List Nat := [442, 765, 405, 156, 235, 34, 575, 95, 884, 1]
def arithmeticMainh : List Nat := [815, 412, 759, 683, 557, 755, 803, 589, 423]
def arithmeticMainu : List Nat := [222, 652, 949, 710, 427, 457, 693, 713]
def arithmeticMainv : List Nat := [965, 954, 976, 133, 33, 391, 139, 102, 30]
def arithmeticMaina : List Nat := [858, 1584, 2841, 3135, 3183, 3380, 3629, 4168, 4013, 3013, 2352, 1644, 1255, 1195, 799, 671, 13]
theorem arithmeticMainAugmentedOrderEight : gate 1031 arithmeticMainf arithmeticMainh arithmeticMainu arithmeticMainv arithmeticMaina = true := by decide
def starMainf : List Nat := [576, 241, 434, 797, 298, 769, 169, 524, 124, 1]
def starMainh : List Nat := [117, 936, 306, 1018, 810, 894, 533, 689, 699]
def starMainu : List Nat := [590, 878, 648, 717, 268, 846, 446, 199]
def starMainv : List Nat := [488, 692, 831, 631, 339, 1011, 215, 879, 631]
def starMaina : List Nat := [385, 1150, 1683, 2891, 3364, 4429, 5224, 4743, 6092, 4911, 4662, 3429, 2959, 2192, 1215, 1042, 428]
theorem starMainAugmentedOrderEight : gate 1031 starMainf starMainh starMainu starMainv starMaina = true := by decide
def arithmeticControlf : List Nat := [71, 251, 340, 950, 649, 933, 369, 45, 688, 1]
def arithmeticControlh : List Nat := [1030, 437, 667, 487, 948, 554, 905, 1024, 767]
def arithmeticControlu : List Nat := [587, 581, 969, 863, 761, 1102, 763, 177]
def arithmeticControlv : List Nat := [1071, 212, 863, 774, 947, 336, 136, 1089, 434]
def arithmeticControla : List Nat := [1014, 775, 1869, 2566, 4022, 4339, 5312, 6531, 6874, 5797, 5425, 4472, 2860, 2198, 1901, 1242, 295]
theorem arithmeticControlAugmentedOrderEight : gate 1129 arithmeticControlf arithmeticControlh arithmeticControlu arithmeticControlv arithmeticControla = true := by decide
def starControlf : List Nat := [121, 167, 686, 707, 667, 849, 111, 539, 177, 1]
def starControlh : List Nat := [216, 605, 918, 821, 143, 111, 817, 236, 566]
def starControlu : List Nat := [1046, 138, 128, 120, 529, 32, 645, 792]
def starControlv : List Nat := [611, 1098, 518, 364, 979, 793, 998, 476, 601]
def starControla : List Nat := [229, 707, 1854, 2455, 2536, 2651, 3045, 4213, 4003, 3951, 3114, 2784, 2259, 1401, 1514, 489, 302]
theorem starControlAugmentedOrderEight : gate 1129 starControlf starControlh starControlu starControlv starControla = true := by decide
end RKCert.Portable.SDIRK8QuinticZeroAdjacentWeightIndependentEighth
end
