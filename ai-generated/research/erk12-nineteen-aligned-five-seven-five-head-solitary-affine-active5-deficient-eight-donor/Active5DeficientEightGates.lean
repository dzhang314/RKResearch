module
public import Init

@[expose] public section

namespace ERK12.FiveHeadDeficientActive5Eight

def dot (sum : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => dot (sum + a*b) as bs
  | _, _ => sum

def coeff (a bRev : List Nat) (lb i : Nat) : Nat :=
  if i < lb then dot 0 a (bRev.drop (lb - 1 - i))
  else dot 0 a (List.replicate (i + 1 - lb) 0 ++ bRev)

def leading (f g : List Nat) (i j : Nat) : Bool :=
  f.length == 197 && g.length == 113 &&
    ((f.getLast?.getD 0)*i)%479 == 1 && ((g.getLast?.getD 0)*j)%479 == 1

def block (f g uRev vRev : List Nat) (start n : Nat) : Bool :=
  uRev.length == 112 && vRev.length == 196 &&
    (List.range n).all (fun k =>
      let i := start + k
      (coeff f uRev 112 i + coeff g vRev 196 i)%479 ==
        (if i == 0 then 1 else 0))

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem primeCheck : (List.range 21).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem residueCheck :
    (2*240-1 : Nat)%479 = 0 ∧
    ((66*163^4 + 84*163^2 + 1 : Nat)%479 = (132*163^3 + 18*163 : Nat)%479) :=
  by decide

def midF : List Nat := [
  107, 251, 170, 151, 248, 291, 471, 384, 98, 101, 137, 111, 433, 6, 268, 127, 277, 170, 323, 24,
  338, 383, 454, 197, 209, 466, 69, 203, 430, 54, 230, 368, 477, 405, 257, 33, 405, 263, 103, 214,
  5, 193, 282, 269, 429, 11, 409, 40, 231, 297, 208, 418, 156, 344, 128, 283, 54, 48, 271, 194,
  238, 337, 22, 430, 387, 50, 318, 178, 203, 149, 325, 428, 348, 461, 136, 215, 450, 380, 308, 193,
  30, 332, 216, 23, 207, 107, 52, 352, 299, 438, 211, 151, 373, 274, 310, 60, 426, 175, 415, 41,
  424, 395, 91, 425, 174, 368, 443, 296, 306, 248, 191, 239, 34, 136, 423, 3, 274, 139, 154, 329,
  196, 6, 382, 276, 221, 386, 351, 210, 364, 339, 406, 460, 21, 21, 156, 335, 213, 313, 203, 396,
  357, 365, 473, 42, 297, 88, 286, 474, 259, 77, 434, 217, 187, 133, 330, 428, 36, 176, 279, 253,
  206, 128, 95, 113, 306, 442, 386, 467, 249, 90, 295, 390, 393, 354, 418, 294, 255, 325, 309, 329,
  17, 185, 226, 320, 385, 443, 409, 60, 193, 293, 359, 58, 379, 408, 414, 237, 467]

def midG : List Nat := [
  359, 92, 34, 169, 69, 71, 457, 169, 33, 138, 215, 312, 63, 476, 25, 286, 175, 75, 55, 89,
  107, 115, 114, 95, 310, 248, 324, 387, 76, 397, 409, 285, 418, 204, 19, 19, 424, 185, 398, 416,
  1, 274, 287, 68, 335, 374, 470, 241, 449, 325, 198, 93, 321, 473, 224, 421, 216, 339, 385, 204,
  322, 348, 315, 218, 389, 385, 192, 413, 442, 228, 183, 233, 354, 215, 24, 395, 278, 10, 175, 257,
  284, 217, 369, 23, 185, 103, 163, 396, 244, 218, 265, 382, 43, 33, 323, 17, 238, 467, 9, 44,
  222, 101, 137, 161, 84, 181, 284, 71, 171, 53, 161, 259, 87]

def midURev : List Nat := [
  16, 16, 150, 438, 118, 154, 35, 337, 287, 44, 53, 445, 283, 382, 315, 338, 143, 433, 416, 39,
  259, 396, 36, 135, 313, 415, 204, 21, 76, 44, 17, 240, 169, 478, 95, 379, 77, 476, 280, 90,
  378, 9, 265, 136, 46, 298, 368, 218, 121, 463, 260, 395, 162, 402, 221, 41, 456, 353, 387, 382,
  462, 395, 196, 243, 235, 247, 355, 328, 46, 247, 148, 247, 166, 80, 70, 147, 43, 321, 424, 113,
  382, 394, 25, 104, 434, 71, 358, 266, 454, 186, 30, 398, 397, 223, 25, 183, 258, 23, 117, 194,
  65, 242, 383, 53, 324, 250, 181, 209, 175, 366, 385, 256]

def midVRev : List Nat := [
  283, 432, 310, 100, 315, 210, 380, 371, 443, 133, 297, 444, 110, 99, 184, 439, 316, 315, 152, 320,
  49, 89, 103, 38, 431, 450, 96, 64, 138, 180, 131, 429, 260, 128, 328, 330, 298, 287, 16, 291,
  378, 386, 398, 54, 81, 218, 39, 256, 122, 257, 20, 363, 279, 458, 468, 109, 233, 21, 241, 258,
  56, 17, 401, 367, 45, 347, 465, 308, 264, 474, 82, 64, 205, 379, 381, 399, 180, 235, 360, 325,
  72, 219, 128, 371, 294, 349, 368, 133, 15, 223, 32, 34, 97, 289, 414, 228, 84, 249, 305, 47,
  229, 139, 415, 156, 185, 38, 59, 36, 377, 51, 273, 356, 162, 199, 407, 53, 2, 354, 93, 246,
  167, 81, 413, 458, 130, 32, 56, 394, 196, 454, 97, 431, 105, 216, 328, 143, 450, 260, 116, 355,
  80, 222, 162, 164, 49, 465, 131, 181, 172, 235, 126, 10, 424, 226, 292, 346, 253, 268, 442, 143,
  272, 476, 51, 187, 415, 351, 47, 453, 12, 452, 213, 417, 398, 123, 147, 460, 296, 370, 241, 138,
  8, 456, 24, 162, 118, 431, 390, 222, 427, 376, 290, 147, 334, 393, 11, 352]

theorem midLeading : leading midF midG 439 468 = true := by decide

theorem midBlock0 : block midF midG midURev midVRev 0 28 = true := by decide
theorem midBlock1 : block midF midG midURev midVRev 28 28 = true := by decide
theorem midBlock2 : block midF midG midURev midVRev 56 28 = true := by decide
theorem midBlock3 : block midF midG midURev midVRev 84 28 = true := by decide
theorem midBlock4 : block midF midG midURev midVRev 112 28 = true := by decide
theorem midBlock5 : block midF midG midURev midVRev 140 28 = true := by decide
theorem midBlock6 : block midF midG midURev midVRev 168 28 = true := by decide
theorem midBlock7 : block midF midG midURev midVRev 196 28 = true := by decide
theorem midBlock8 : block midF midG midURev midVRev 224 28 = true := by decide
theorem midBlock9 : block midF midG midURev midVRev 252 28 = true := by decide
theorem midBlock10 : block midF midG midURev midVRev 280 28 = true := by decide

def quarticF : List Nat := [
  130, 141, 5, 346, 384, 177, 177, 313, 89, 387, 18, 209, 259, 379, 170, 446, 86, 74, 10, 406,
  375, 34, 362, 325, 110, 270, 1, 217, 408, 213, 100, 18, 115, 118, 131, 140, 201, 296, 198, 251,
  233, 378, 385, 411, 144, 313, 174, 237, 235, 175, 377, 112, 214, 379, 21, 146, 463, 110, 413, 363,
  323, 153, 260, 290, 274, 88, 445, 344, 91, 113, 89, 339, 119, 47, 247, 280, 364, 304, 225, 262,
  437, 20, 327, 191, 246, 128, 435, 321, 360, 90, 215, 387, 402, 325, 264, 433, 66, 49, 380, 110,
  311, 351, 10, 469, 392, 373, 52, 463, 247, 453, 28, 359, 122, 250, 81, 347, 306, 270, 204, 62,
  439, 181, 217, 204, 401, 106, 229, 470, 290, 117, 114, 177, 348, 386, 57, 472, 269, 429, 289, 137,
  407, 184, 111, 257, 391, 1, 321, 308, 184, 236, 93, 56, 158, 406, 450, 359, 428, 162, 246, 308,
  454, 7, 296, 353, 6, 14, 88, 125, 264, 326, 103, 61, 447, 421, 477, 57, 180, 226, 171, 42,
  463, 402, 169, 400, 343, 91, 354, 56, 464, 93, 42, 452, 61, 64, 307, 379, 8]

def quarticG : List Nat := [
  351, 101, 339, 209, 376, 395, 366, 297, 17, 249, 199, 251, 242, 151, 261, 227, 166, 218, 245, 379,
  22, 22, 428, 115, 105, 263, 212, 42, 419, 350, 267, 376, 338, 246, 257, 434, 43, 65, 147, 472,
  369, 252, 154, 424, 366, 3, 214, 236, 306, 87, 355, 73, 438, 140, 1, 55, 309, 189, 199, 163,
  460, 324, 446, 310, 204, 93, 302, 189, 257, 123, 338, 325, 221, 271, 411, 119, 328, 359, 177, 368,
  243, 400, 358, 358, 352, 438, 318, 41, 348, 29, 226, 319, 154, 101, 22, 312, 444, 278, 447, 10,
  129, 41, 237, 418, 348, 364, 321, 132, 212, 344, 305, 334, 161]

def quarticURev : List Nat := [
  115, 248, 77, 57, 275, 463, 241, 438, 100, 102, 474, 335, 441, 201, 249, 284, 376, 409, 172, 72,
  339, 73, 349, 3, 123, 62, 114, 167, 91, 213, 414, 168, 449, 2, 364, 289, 342, 292, 30, 36,
  379, 332, 269, 473, 187, 47, 204, 211, 346, 149, 319, 148, 162, 357, 269, 64, 348, 448, 188, 23,
  48, 404, 149, 382, 213, 190, 280, 14, 6, 219, 382, 61, 467, 64, 437, 373, 23, 35, 171, 261,
  232, 472, 5, 298, 234, 300, 409, 400, 200, 104, 400, 13, 292, 102, 280, 452, 451, 372, 338, 451,
  206, 178, 282, 106, 220, 165, 373, 447, 242, 309, 114, 210]

def quarticVRev : List Nat := [
  268, 357, 313, 398, 248, 35, 72, 222, 132, 269, 243, 130, 320, 284, 143, 121, 234, 188, 277, 45,
  30, 311, 71, 461, 419, 185, 248, 373, 243, 167, 348, 192, 90, 424, 179, 211, 271, 151, 397, 110,
  303, 111, 241, 119, 294, 400, 239, 118, 323, 17, 197, 170, 157, 28, 320, 185, 353, 465, 103, 229,
  325, 349, 167, 41, 437, 291, 455, 381, 61, 66, 55, 376, 333, 172, 313, 66, 293, 392, 338, 292,
  122, 397, 324, 196, 439, 270, 85, 115, 253, 5, 318, 305, 251, 442, 92, 105, 134, 462, 22, 85,
  219, 195, 39, 411, 413, 159, 226, 251, 24, 261, 82, 344, 313, 241, 458, 421, 311, 417, 456, 151,
  200, 111, 117, 319, 406, 275, 179, 9, 105, 398, 15, 290, 314, 414, 45, 179, 292, 442, 419, 28,
  321, 411, 429, 367, 319, 408, 305, 137, 277, 381, 154, 141, 180, 185, 213, 442, 281, 291, 424, 331,
  169, 340, 205, 71, 275, 138, 243, 202, 136, 29, 440, 304, 344, 224, 394, 224, 264, 218, 159, 2,
  332, 442, 198, 309, 160, 305, 12, 471, 17, 379, 92, 339, 4, 163, 107, 464]

theorem quarticLeading : leading quarticF quarticG 60 360 = true := by decide

theorem quarticBlock0 : block quarticF quarticG quarticURev quarticVRev 0 28 = true := by decide
theorem quarticBlock1 : block quarticF quarticG quarticURev quarticVRev 28 28 = true := by decide
theorem quarticBlock2 : block quarticF quarticG quarticURev quarticVRev 56 28 = true := by decide
theorem quarticBlock3 : block quarticF quarticG quarticURev quarticVRev 84 28 = true := by decide
theorem quarticBlock4 : block quarticF quarticG quarticURev quarticVRev 112 28 = true := by decide
theorem quarticBlock5 : block quarticF quarticG quarticURev quarticVRev 140 28 = true := by decide
theorem quarticBlock6 : block quarticF quarticG quarticURev quarticVRev 168 28 = true := by decide
theorem quarticBlock7 : block quarticF quarticG quarticURev quarticVRev 196 28 = true := by decide
theorem quarticBlock8 : block quarticF quarticG quarticURev quarticVRev 224 28 = true := by decide
theorem quarticBlock9 : block quarticF quarticG quarticURev quarticVRev 252 28 = true := by decide
theorem quarticBlock10 : block quarticF quarticG quarticURev quarticVRev 280 28 = true := by decide

-- The certified lengths make every coefficient above 307 zero.
end ERK12.FiveHeadDeficientActive5Eight
