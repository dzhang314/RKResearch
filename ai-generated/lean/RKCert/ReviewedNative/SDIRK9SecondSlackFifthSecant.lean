module

public import Init

/-! Finite homogeneous rank and split-direction receipts for the ordinary two-site gate. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SecondSlackFifthSecant
def dp (a b : List Nat) : Nat := (List.zipWith (·*·) a b).sum
def trM (a : List (List Nat)) : List (List Nat) :=
  (List.range 6).map (fun j => a.map (fun row => row[j]!))
def matProd (a b : List (List Nat)) (p : Nat) : List (List Nat) :=
  a.map (fun row => (trM b).map (fun col => dp row col % p))
def ident : List (List Nat) := (List.range 6).map (fun i => (List.range 6).map (fun j => if i=j then 1 else 0))
def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun c q => (c+q*x)%p) 0
theorem directions349 : hor [274, 68, 78] 6 349 = 0 ∧ hor [274, 68, 78] 190 349 = 0 ∧ (78 : Nat) ≠ 0 ∧ (6 : Nat) ≠ 190 := by decide
theorem veto349_6 : matProd [[12, 249, 0, 24, 24, 149], [302, 195, 192, 15, 271, 125], [342, 155, 281, 16, 293, 237], [40, 15, 28, 98, 49, 133], [123, 238, 264, 175, 277, 132], [0, 0, 0, 0, 67, 288]] [[291, 287, 324, 201, 250, 190], [139, 190, 300, 95, 241, 346], [227, 330, 239, 325, 341, 173], [288, 4, 66, 160, 50, 258], [308, 39, 124, 171, 308, 328], [98, 60, 325, 102, 98, 160]] 349 = ident := by decide
theorem veto349_190 : matProd [[44, 117, 0, 48, 88, 234], [285, 326, 31, 319, 194, 77], [171, 238, 260, 249, 146, 243], [212, 201, 19, 184, 253, 281], [282, 309, 322, 337, 120, 264], [0, 0, 0, 0, 67, 288]] [[310, 219, 247, 111, 278, 285], [97, 307, 167, 214, 56, 170], [212, 70, 114, 323, 255, 11], [253, 180, 43, 334, 119, 110], [263, 140, 229, 329, 232, 275], [163, 108, 57, 184, 169, 159]] 349 = ident := by decide
theorem directions383 : hor [287, 326, 219] 162 383 = 0 ∧ hor [287, 326, 219] 237 383 = 0 ∧ (219 : Nat) ≠ 0 ∧ (162 : Nat) ≠ 237 := by decide
theorem veto383_162 : matProd [[164, 321, 0, 367, 328, 259], [245, 34, 234, 39, 196, 90], [219, 249, 223, 102, 24, 191], [376, 74, 377, 56, 299, 74], [0, 186, 106, 76, 311, 348], [0, 0, 0, 0, 122, 5]] [[268, 116, 59, 38, 182, 182], [61, 28, 37, 65, 294, 2], [3, 358, 155, 324, 116, 42], [271, 205, 203, 178, 153, 377], [186, 159, 164, 226, 90, 278], [364, 27, 288, 154, 102, 111]] 383 = ident := by decide
theorem veto383_237 : matProd [[271, 304, 0, 253, 159, 225], [44, 177, 374, 321, 278, 270], [131, 29, 311, 203, 368, 3], [163, 188, 286, 298, 53, 363], [122, 113, 22, 24, 167, 210], [0, 0, 0, 0, 122, 5]] [[219, 144, 149, 359, 197, 260], [368, 373, 41, 347, 41, 167], [283, 328, 281, 306, 18, 186], [141, 223, 48, 215, 291, 326], [10, 318, 214, 56, 381, 99], [139, 54, 217, 89, 202, 189]] 383 = ident := by decide
end RKCert.Portable.SDIRK9SecondSlackFifthSecant
end
