module

public import Init

set_option maxRecDepth 16384

/-! Two complete-place, degree-72 x-projection coprimality receipts.
    The original physical flag transport and guarded reductions are proved in the companion text. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FreeSecondSlackFifth
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def testBlock (p lo : Nat) (f g a b : List Nat) : Bool :=
  (List.range 8).all fun j =>
    let x := lo+j
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f191 : List Nat := [6, 134, 101, 95, 113, 66, 96, 116, 67, 93, 94, 118, 15, 169, 129, 160, 110, 124, 80, 31, 123, 84, 128, 124, 30, 53, 156, 190, 13, 108, 70, 161, 136, 137, 34, 47, 179, 159, 119, 55, 116, 26, 169, 103, 117, 161, 162, 46, 146, 7, 59, 97, 94, 104, 92, 74, 48, 112, 129, 66, 188, 176, 159, 42, 123, 174, 36, 76, 116, 94, 92, 30, 1]
def g191 : List Nat := [140, 43, 149, 63, 81, 162, 99, 97, 5, 146, 66, 143, 47, 169, 169, 91, 154, 121, 33, 98, 132, 179, 10, 124, 173, 140, 135, 166, 116, 158, 21, 105, 125, 34, 2, 46, 128, 147, 4, 120, 48, 71, 48, 28, 86, 6, 142, 139, 149, 96, 36, 169, 8, 174, 168, 84, 164, 186, 72, 26, 73, 62, 123, 22, 39, 87, 16, 181, 53, 163, 162, 136, 1]
def a191 : List Nat := [36, 94, 94, 28, 115, 108, 129, 60, 112, 66, 41, 99, 128, 20, 44, 63, 49, 185, 48, 16, 87, 99, 49, 14, 93, 48, 45, 65, 99, 169, 47, 36, 17, 187, 77, 83, 58, 12, 104, 104, 137, 118, 162, 93, 131, 168, 151, 128, 80, 2, 11, 53, 152, 127, 39, 67, 11, 175, 8, 77, 15, 131, 57, 132, 30, 153, 184, 70, 142, 48, 77, 75]
def b191 : List Nat := [169, 162, 132, 31, 19, 175, 113, 131, 150, 187, 148, 69, 180, 54, 137, 139, 165, 146, 6, 60, 147, 164, 63, 153, 99, 65, 175, 92, 164, 147, 118, 14, 48, 149, 51, 178, 63, 130, 56, 148, 0, 30, 26, 62, 156, 71, 138, 142, 153, 86, 89, 124, 76, 71, 80, 34, 135, 169, 105, 134, 162, 115, 26, 181, 8, 73, 79, 140, 11, 45, 42, 116]
theorem fibre191_0 : testBlock 191 0 f191 g191 a191 b191 = true := by decide
theorem fibre191_1 : testBlock 191 8 f191 g191 a191 b191 = true := by decide
theorem fibre191_2 : testBlock 191 16 f191 g191 a191 b191 = true := by decide
theorem fibre191_3 : testBlock 191 24 f191 g191 a191 b191 = true := by decide
theorem fibre191_4 : testBlock 191 32 f191 g191 a191 b191 = true := by decide
theorem fibre191_5 : testBlock 191 40 f191 g191 a191 b191 = true := by decide
theorem fibre191_6 : testBlock 191 48 f191 g191 a191 b191 = true := by decide
theorem fibre191_7 : testBlock 191 56 f191 g191 a191 b191 = true := by decide
theorem fibre191_8 : testBlock 191 64 f191 g191 a191 b191 = true := by decide
theorem fibre191_9 : testBlock 191 72 f191 g191 a191 b191 = true := by decide
theorem fibre191_10 : testBlock 191 80 f191 g191 a191 b191 = true := by decide
theorem fibre191_11 : testBlock 191 88 f191 g191 a191 b191 = true := by decide
theorem fibre191_12 : testBlock 191 96 f191 g191 a191 b191 = true := by decide
theorem fibre191_13 : testBlock 191 104 f191 g191 a191 b191 = true := by decide
theorem fibre191_14 : testBlock 191 112 f191 g191 a191 b191 = true := by decide
theorem fibre191_15 : testBlock 191 120 f191 g191 a191 b191 = true := by decide
theorem fibre191_16 : testBlock 191 128 f191 g191 a191 b191 = true := by decide
theorem fibre191_17 : testBlock 191 136 f191 g191 a191 b191 = true := by decide
def f233 : List Nat := [220, 16, 116, 35, 29, 200, 106, 36, 23, 139, 173, 157, 55, 55, 11, 68, 106, 146, 41, 95, 19, 42, 95, 160, 100, 128, 45, 184, 121, 194, 101, 126, 68, 10, 111, 40, 14, 11, 36, 230, 107, 232, 114, 225, 157, 127, 119, 151, 62, 63, 218, 170, 108, 68, 12, 174, 60, 172, 16, 48, 32, 74, 146, 132, 162, 114, 41, 87, 119, 201, 115, 27, 1]
def g233 : List Nat := [93, 187, 66, 28, 126, 220, 164, 149, 216, 29, 33, 90, 205, 5, 85, 197, 111, 197, 10, 84, 106, 187, 186, 97, 203, 76, 103, 156, 136, 133, 150, 21, 35, 222, 26, 222, 219, 178, 210, 180, 139, 220, 232, 188, 196, 230, 41, 196, 162, 135, 18, 179, 183, 26, 108, 206, 202, 90, 164, 116, 199, 144, 121, 206, 76, 17, 151, 88, 232, 6, 126, 129, 1]
def a233 : List Nat := [123, 200, 220, 117, 144, 3, 221, 98, 49, 53, 154, 157, 172, 176, 186, 12, 169, 109, 160, 43, 217, 183, 181, 211, 145, 187, 211, 188, 109, 148, 129, 200, 35, 164, 102, 183, 53, 102, 8, 224, 81, 12, 104, 15, 119, 177, 103, 102, 137, 132, 200, 33, 193, 183, 44, 41, 222, 115, 74, 37, 195, 39, 230, 83, 115, 96, 101, 18, 79, 143, 174, 52]
def b233 : List Nat := [155, 101, 71, 53, 99, 69, 3, 218, 103, 128, 213, 199, 17, 95, 107, 101, 132, 28, 27, 66, 59, 191, 44, 126, 127, 10, 183, 106, 190, 36, 60, 109, 145, 124, 16, 0, 46, 205, 35, 61, 71, 30, 118, 171, 136, 153, 180, 66, 108, 175, 110, 110, 49, 72, 124, 49, 101, 210, 93, 127, 14, 69, 122, 155, 98, 81, 45, 29, 171, 108, 4, 181]
theorem fibre233_0 : testBlock 233 0 f233 g233 a233 b233 = true := by decide
theorem fibre233_1 : testBlock 233 8 f233 g233 a233 b233 = true := by decide
theorem fibre233_2 : testBlock 233 16 f233 g233 a233 b233 = true := by decide
theorem fibre233_3 : testBlock 233 24 f233 g233 a233 b233 = true := by decide
theorem fibre233_4 : testBlock 233 32 f233 g233 a233 b233 = true := by decide
theorem fibre233_5 : testBlock 233 40 f233 g233 a233 b233 = true := by decide
theorem fibre233_6 : testBlock 233 48 f233 g233 a233 b233 = true := by decide
theorem fibre233_7 : testBlock 233 56 f233 g233 a233 b233 = true := by decide
theorem fibre233_8 : testBlock 233 64 f233 g233 a233 b233 = true := by decide
theorem fibre233_9 : testBlock 233 72 f233 g233 a233 b233 = true := by decide
theorem fibre233_10 : testBlock 233 80 f233 g233 a233 b233 = true := by decide
theorem fibre233_11 : testBlock 233 88 f233 g233 a233 b233 = true := by decide
theorem fibre233_12 : testBlock 233 96 f233 g233 a233 b233 = true := by decide
theorem fibre233_13 : testBlock 233 104 f233 g233 a233 b233 = true := by decide
theorem fibre233_14 : testBlock 233 112 f233 g233 a233 b233 = true := by decide
theorem fibre233_15 : testBlock 233 120 f233 g233 a233 b233 = true := by decide
theorem fibre233_16 : testBlock 233 128 f233 g233 a233 b233 = true := by decide
theorem fibre233_17 : testBlock 233 136 f233 g233 a233 b233 = true := by decide
end RKCert.Portable.SDIRK9FreeSecondSlackFifth
end
