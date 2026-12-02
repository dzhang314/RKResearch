module

public import Init

/-! Finite full marked fibres of the genuine ordinary first-slack square. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9OrdinaryFirstSlackSquare
set_option maxRecDepth 3000
def atN (v : List Nat) (i : Nat) : Nat := v[i]?.getD 0
def atM (a : List (List Nat)) (i j : Nat) : Nat := atN (a[i]?.getD []) j
def rowDot (a b : List Nat) : Nat :=
  (List.range a.length).foldl (fun s i => s+atN a i * atN b i) 0
def sys (p : Nat) (h d : List Nat) : List (List Nat) :=
  ((List.range 5).map fun (m : Nat) => (h.map fun x => x^m % p) ++ [0]) ++
  ((List.range 3).map fun (m : Nat) =>
    ((List.range 5).map fun (i : Nat) => (atN h i)^m*atN d i % p) ++ [0,(atN h 5)^m % p])
def check (p : Nat) (h d rhs w : List Nat) (inv : List (List Nat)) (res : Nat) : Bool :=
  let a := sys p h d
  ((List.range 7).all fun i => (List.range 7).all fun j =>
    ((List.range 7).foldl (fun s k => s+atM inv i k * atM a k j) 0 % p) ==
      (if i == j then 1 else 0)) &&
  ((List.range 8).all fun i => rowDot (a[i]?.getD []) w % p == atN rhs i) &&
  ((atN w 6)^2 + atN w 5*((List.range 5).foldl (fun s i => s+atN w i*(atN d i)^2) 0)) % p == res &&
  decide (0 < res ∧ res < p)
def D (q : Int) : Int := ([9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543] : List Int).foldr (fun c z => c+q*z) 0
def lead (q : Int) : Int := q^3-4*q^2-q+2
def F (q z : Int) : Int := lead q*z^2 + (2*q^4-14*q^3+22*q^2+10*q-12)*z -8*q^4+40*q^3-48*q^2-8*q+16
def roots (p q z u : Int) : Bool :=
  D q % p == 0 && decide (lead q % p ≠ 0) && decide (z % p ≠ u % p) &&
  decide (z % p ≠ 2*q % p) && decide (u % p ≠ 2*q % p) && F q z % p == 0 && F q u % p == 0
theorem roots1009 : roots 1009 277 497 973 = true := by decide
theorem fibre1009x497 : check 1009 [0, 277, 734, 554, 497, 831] [505, 255, 255, 536, 536] [532, 491, 809, 273, 157, 0, 0, 0] [21, 421, 687, 24, 470, 927, 48] [[139, 47, 633, 769, 21, 733, 656], [480, 96, 956, 583, 433, 49, 176], [43, 800, 639, 799, 811, 923, 453], [408, 894, 925, 613, 73, 193, 755], [5, 327, 548, 521, 163, 999, 170], [944, 863, 335, 751, 517, 130, 817], [870, 420, 609, 454, 738, 278, 336]] 347 = true := by decide
theorem fibre1009x973 : check 1009 [0, 277, 734, 554, 973, 831] [505, 255, 255, 536, 536] [532, 491, 809, 273, 157, 0, 0, 0] [801, 956, 755, 187, 205, 655, 456] [[684, 375, 834, 45, 635, 652, 15], [110, 114, 764, 371, 479, 789, 713], [194, 989, 641, 591, 285, 621, 542], [399, 709, 544, 886, 385, 211, 449], [292, 733, 926, 560, 640, 425, 847], [340, 107, 327, 574, 603, 329, 461], [767, 545, 621, 215, 609, 484, 870]] 129 = true := by decide
theorem roots1021 : roots 1021 499 420 630 = true := by decide
theorem fibre1021x420 : check 1021 [0, 499, 524, 998, 420, 476] [511, 561, 561, 431, 431] [613, 314, 560, 798, 715, 0, 0, 0] [465, 245, 295, 459, 433, 758, 19] [[13, 1015, 535, 211, 827, 997, 532], [946, 921, 823, 37, 695, 150, 759], [998, 373, 516, 280, 422, 46, 682], [71, 653, 455, 452, 887, 879, 425], [564, 564, 784, 870, 883, 914, 500], [472, 558, 971, 192, 370, 77, 165], [291, 267, 494, 158, 171, 439, 501]] 154 = true := by decide
theorem fibre1021x630 : check 1021 [0, 499, 524, 998, 630, 476] [511, 561, 561, 431, 431] [613, 314, 560, 798, 715, 0, 0, 0] [415, 427, 207, 221, 190, 174, 450] [[311, 292, 942, 410, 211, 401, 130], [188, 163, 240, 497, 446, 645, 507], [624, 1020, 293, 181, 318, 794, 97], [591, 152, 432, 950, 977, 860, 676], [297, 297, 87, 469, 503, 427, 915], [32, 118, 48, 556, 608, 957, 738], [336, 312, 600, 260, 866, 349, 454]] 798 = true := by decide
end RKCert.Portable.SDIRK9OrdinaryFirstSlackSquare
end
