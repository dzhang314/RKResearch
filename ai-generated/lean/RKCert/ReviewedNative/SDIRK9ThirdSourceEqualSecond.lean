module

public import Init

/-! Finite homogeneous rank and split-direction receipts for the ordinary two-site gate. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSourceEqualSecond
def dp (a b : List Nat) : Nat := (List.zipWith (·*·) a b).sum
def trM (a : List (List Nat)) : List (List Nat) :=
  (List.range 6).map (fun j => a.map (fun row => row[j]!))
def matProd (a b : List (List Nat)) (p : Nat) : List (List Nat) :=
  a.map (fun row => (trM b).map (fun col => dp row col % p))
def ident : List (List Nat) := (List.range 6).map (fun i => (List.range 6).map (fun j => if i=j then 1 else 0))
def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun c q => (c+q*x)%p) 0
theorem directions103 : hor [48, 52, 58] 18 103 = 0 ∧ hor [48, 52, 58] 77 103 = 0 ∧ (58 : Nat) ≠ 0 ∧ (18 : Nat) ≠ 77 := by decide
theorem veto103_18 : matProd [[19, 39, 0, 45, 19, 39], [26, 29, 65, 62, 91, 101], [91, 32, 78, 79, 98, 29], [24, 38, 85, 81, 94, 98], [95, 36, 28, 26, 70, 85], [0, 0, 0, 0, 88, 18]] [[91, 100, 100, 95, 58, 92], [63, 97, 73, 49, 26, 8], [16, 36, 24, 9, 43, 62], [10, 82, 41, 25, 72, 69], [64, 70, 70, 44, 46, 32], [19, 24, 24, 71, 4, 21]] 103 = ident := by decide
theorem veto103_77 : matProd [[7, 14, 0, 30, 7, 14], [30, 34, 100, 24, 2, 39], [88, 57, 59, 2, 47, 49], [63, 48, 94, 99, 57, 87], [78, 49, 0, 86, 27, 13], [0, 0, 0, 0, 88, 18]] [[69, 59, 27, 20, 46, 50], [20, 5, 65, 1, 74, 76], [2, 11, 80, 40, 13, 92], [74, 25, 27, 100, 97, 11], [72, 2, 32, 26, 73, 69], [60, 36, 61, 56, 78, 69]] 103 = ident := by decide
theorem directions331 : hor [213, 312, 319] 95 331 = 0 ∧ hor [213, 312, 319] 262 331 = 0 ∧ (319 : Nat) ≠ 0 ∧ (95 : Nat) ≠ 262 := by decide
theorem veto331_95 : matProd [[273, 274, 0, 139, 273, 274], [251, 20, 179, 23, 18, 18], [156, 289, 242, 241, 304, 236], [144, 240, 47, 2, 275, 260], [52, 267, 239, 175, 231, 229], [0, 0, 0, 0, 7, 294]] [[82, 2, 312, 330, 288, 26], [153, 312, 319, 56, 86, 157], [204, 258, 140, 173, 311, 159], [118, 174, 108, 261, 40, 249], [219, 30, 168, 212, 256, 173], [113, 283, 327, 58, 120, 149]] 331 = ident := by decide
theorem veto331_262 : matProd [[149, 226, 0, 15, 149, 226], [84, 147, 40, 106, 241, 257], [108, 88, 284, 118, 62, 108], [114, 126, 162, 289, 11, 37], [37, 72, 320, 19, 64, 327], [0, 0, 0, 0, 7, 294]] [[4, 231, 142, 40, 40, 111], [214, 327, 41, 130, 130, 21], [129, 43, 22, 159, 117, 170], [227, 262, 15, 155, 72, 150], [52, 3, 85, 66, 48, 48], [314, 260, 195, 93, 188, 18]] 331 = ident := by decide
end RKCert.Portable.SDIRK9ThirdSourceEqualSecond
end
