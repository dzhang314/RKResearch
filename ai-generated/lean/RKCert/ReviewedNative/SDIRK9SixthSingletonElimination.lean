module

public import Init

set_option maxRecDepth 8192

/-! Two complete-place, degree-45 x-projection coprimality receipts.
    The original physical flag transport and guarded reductions are proved in the companion text. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SixthSingletonElimination
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def testBlock (p lo : Nat) (f g a b : List Nat) : Bool :=
  (List.range 10).all fun j =>
    let x := lo+j
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f191 : List Nat := [43, 92, 86, 148, 142, 107, 145, 11, 138, 4, 26, 47, 165, 155, 116, 137, 114, 190, 38, 88, 157, 74, 115, 29, 86, 157, 53, 188, 162, 77, 19, 21, 62, 40, 158, 160, 62, 153, 37, 75, 187, 136, 160, 20, 12, 1]
def g191 : List Nat := [15, 111, 132, 69, 28, 125, 73, 161, 79, 99, 37, 169, 89, 41, 184, 99, 152, 170, 107, 16, 23, 23, 135, 97, 131, 51, 55, 16, 73, 93, 122, 10, 37, 28, 163, 46, 133, 57, 34, 143, 180, 162, 147, 176, 36, 1]
def a191 : List Nat := [109, 46, 183, 7, 189, 119, 70, 123, 173, 39, 171, 94, 163, 162, 134, 41, 91, 68, 42, 129, 67, 37, 82, 59, 52, 28, 189, 160, 51, 165, 135, 99, 17, 129, 161, 39, 132, 140, 91, 3, 37, 164, 35, 10, 110]
def b191 : List Nat := [146, 182, 126, 30, 17, 84, 26, 49, 82, 160, 54, 8, 96, 53, 104, 145, 69, 54, 81, 10, 79, 170, 27, 141, 71, 161, 26, 27, 152, 70, 47, 32, 132, 26, 4, 134, 181, 26, 57, 123, 106, 51, 62, 147, 81]
theorem fibre191_0 : testBlock 191 0 f191 g191 a191 b191 = true := by decide
theorem fibre191_1 : testBlock 191 10 f191 g191 a191 b191 = true := by decide
theorem fibre191_2 : testBlock 191 20 f191 g191 a191 b191 = true := by decide
theorem fibre191_3 : testBlock 191 30 f191 g191 a191 b191 = true := by decide
theorem fibre191_4 : testBlock 191 40 f191 g191 a191 b191 = true := by decide
theorem fibre191_5 : testBlock 191 50 f191 g191 a191 b191 = true := by decide
theorem fibre191_6 : testBlock 191 60 f191 g191 a191 b191 = true := by decide
theorem fibre191_7 : testBlock 191 70 f191 g191 a191 b191 = true := by decide
theorem fibre191_8 : testBlock 191 80 f191 g191 a191 b191 = true := by decide
def f233 : List Nat := [230, 99, 232, 121, 41, 65, 172, 222, 192, 57, 177, 82, 179, 15, 183, 231, 178, 34, 148, 116, 226, 28, 46, 132, 124, 2, 162, 171, 72, 119, 81, 23, 97, 190, 130, 207, 40, 31, 32, 26, 82, 84, 208, 186, 199, 1]
def g233 : List Nat := [56, 215, 82, 133, 8, 127, 93, 40, 135, 37, 142, 212, 155, 76, 106, 197, 175, 59, 13, 53, 12, 96, 59, 116, 7, 36, 93, 153, 42, 156, 49, 20, 100, 162, 99, 208, 164, 173, 162, 187, 158, 100, 46, 110, 176, 1]
def a233 : List Nat := [229, 100, 131, 93, 164, 220, 224, 83, 208, 42, 212, 97, 7, 213, 176, 138, 223, 10, 31, 20, 99, 176, 120, 227, 127, 59, 103, 17, 83, 90, 58, 69, 180, 110, 118, 110, 180, 29, 165, 205, 75, 24, 75, 21, 125]
def b233 : List Nat := [212, 14, 36, 12, 112, 12, 104, 40, 126, 8, 117, 81, 204, 111, 199, 194, 34, 187, 92, 56, 5, 219, 87, 219, 141, 116, 11, 73, 29, 229, 9, 116, 62, 203, 124, 128, 55, 212, 204, 224, 29, 57, 118, 133, 108]
theorem fibre233_0 : testBlock 233 0 f233 g233 a233 b233 = true := by decide
theorem fibre233_1 : testBlock 233 10 f233 g233 a233 b233 = true := by decide
theorem fibre233_2 : testBlock 233 20 f233 g233 a233 b233 = true := by decide
theorem fibre233_3 : testBlock 233 30 f233 g233 a233 b233 = true := by decide
theorem fibre233_4 : testBlock 233 40 f233 g233 a233 b233 = true := by decide
theorem fibre233_5 : testBlock 233 50 f233 g233 a233 b233 = true := by decide
theorem fibre233_6 : testBlock 233 60 f233 g233 a233 b233 = true := by decide
theorem fibre233_7 : testBlock 233 70 f233 g233 a233 b233 = true := by decide
theorem fibre233_8 : testBlock 233 80 f233 g233 a233 b233 = true := by decide
end RKCert.Portable.SDIRK9SixthSingletonElimination
end
