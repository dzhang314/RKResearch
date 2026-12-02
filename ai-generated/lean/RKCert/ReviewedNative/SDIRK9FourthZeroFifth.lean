module

public import Init

set_option maxRecDepth 16384

/-! Two complete-place, degree-72 x-projection coprimality receipts.
    The original physical flag transport and guarded reductions are proved in the companion text. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FourthZeroFifth
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def testBlock (p lo : Nat) (f g a b : List Nat) : Bool :=
  (List.range 8).all fun j =>
    let x := lo+j
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f191 : List Nat := [135, 37, 106, 2, 119, 161, 93, 178, 105, 185, 141, 133, 41, 158, 137, 52, 172, 67, 116, 39, 25, 8, 107, 26, 18, 4, 179, 154, 144, 143, 182, 123, 52, 168, 48, 155, 57, 110, 2, 111, 60, 27, 85, 168, 94, 42, 72, 98, 143, 134, 165, 44, 66, 36, 8, 178, 138, 64, 78, 61, 152, 10, 26, 57, 9, 23, 99, 19, 151, 8, 9, 21, 1]
def g191 : List Nat := [29, 12, 133, 189, 189, 88, 127, 64, 15, 67, 73, 154, 61, 89, 34, 121, 8, 177, 23, 111, 19, 144, 72, 53, 63, 188, 151, 41, 150, 1, 28, 86, 115, 142, 33, 162, 86, 100, 55, 185, 155, 149, 110, 150, 54, 89, 184, 105, 46, 7, 62, 157, 4, 11, 128, 9, 69, 106, 14, 189, 187, 3, 146, 13, 133, 168, 4, 128, 96, 100, 34, 15, 1]
def a191 : List Nat := [77, 154, 188, 10, 59, 183, 155, 14, 15, 149, 44, 185, 137, 172, 152, 93, 162, 137, 1, 156, 99, 158, 57, 138, 34, 146, 10, 129, 153, 175, 78, 67, 1, 90, 53, 110, 105, 137, 41, 148, 84, 99, 64, 184, 98, 185, 15, 56, 73, 187, 133, 88, 85, 99, 144, 122, 101, 140, 112, 139, 131, 6, 14, 98, 148, 177, 11, 79, 135, 26, 85, 10]
def b191 : List Nat := [17, 146, 188, 105, 103, 72, 171, 88, 117, 188, 161, 84, 99, 108, 185, 2, 188, 135, 81, 160, 76, 99, 73, 163, 8, 163, 161, 160, 119, 82, 77, 137, 11, 74, 5, 54, 59, 165, 93, 93, 105, 123, 138, 85, 162, 94, 58, 116, 140, 87, 49, 179, 82, 185, 77, 38, 99, 50, 6, 64, 2, 84, 107, 186, 93, 116, 54, 25, 160, 41, 46, 181]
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
def f233 : List Nat := [193, 183, 30, 187, 153, 184, 88, 28, 38, 9, 117, 76, 117, 175, 124, 39, 8, 178, 103, 211, 213, 199, 76, 216, 73, 229, 146, 79, 57, 197, 200, 152, 227, 210, 222, 150, 55, 130, 131, 225, 92, 72, 39, 73, 82, 197, 71, 161, 119, 60, 72, 224, 44, 14, 192, 41, 114, 207, 95, 215, 65, 22, 109, 149, 3, 159, 38, 181, 202, 212, 186, 143, 1]
def g233 : List Nat := [19, 53, 102, 108, 176, 55, 137, 177, 206, 35, 64, 197, 93, 35, 163, 81, 165, 119, 54, 160, 71, 56, 116, 168, 196, 190, 217, 105, 189, 146, 54, 35, 93, 15, 108, 146, 138, 68, 104, 52, 82, 217, 218, 79, 187, 52, 144, 215, 139, 76, 72, 157, 22, 123, 145, 92, 80, 48, 61, 217, 84, 51, 227, 144, 79, 64, 76, 87, 67, 125, 149, 84, 1]
def a233 : List Nat := [54, 79, 196, 140, 68, 207, 13, 145, 46, 28, 81, 193, 185, 98, 86, 16, 223, 153, 14, 232, 165, 50, 157, 214, 217, 75, 144, 34, 223, 86, 88, 173, 0, 61, 32, 191, 168, 225, 22, 20, 70, 10, 6, 86, 194, 176, 226, 98, 16, 156, 198, 228, 144, 66, 17, 52, 42, 39, 59, 170, 76, 115, 154, 188, 186, 104, 190, 58, 215, 81, 133, 50]
def b233 : List Nat := [126, 6, 210, 120, 177, 72, 128, 77, 212, 157, 229, 152, 68, 103, 22, 140, 0, 217, 111, 83, 60, 4, 221, 144, 220, 138, 226, 134, 55, 78, 93, 35, 133, 226, 138, 68, 49, 151, 110, 1, 76, 111, 180, 25, 58, 148, 49, 196, 116, 36, 182, 38, 106, 227, 191, 128, 211, 192, 79, 141, 176, 100, 91, 149, 62, 203, 119, 113, 128, 129, 179, 183]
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
end RKCert.Portable.SDIRK9FourthZeroFifth
end
