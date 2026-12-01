module
public import Init

@[expose] public section

namespace ERK12.FiveHeadNinthDonorOffCubic

def dot (sum : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => dot (sum+a*b) as bs
  | _, _ => sum

def coeff (a bRev : List Nat) (lb i : Nat) : Nat :=
  if i < lb then dot 0 a (bRev.drop (lb-1-i))
  else dot 0 a (List.replicate (i+1-lb) 0 ++ bRev)

def leading (f g : List Nat) (n m a b : Nat) : Bool :=
  f.length == n+1 && g.length == m+1 &&
    ((f.getLast?.getD 0)*a)%479 == 1 && ((g.getLast?.getD 0)*b)%479 == 1

def block (f g uRev vRev : List Nat) (n m start len : Nat) : Bool :=
  uRev.length == m && vRev.length == n &&
    (List.range len).all (fun i =>
      let j := start+i
      (coeff f uRev m j + coeff g vRev n j)%479 == if j == 0 then 1 else 0)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem primeCheck : (List.range 21).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem nodeCheck :
    (2*240-1 : Nat)%479 = 0 ∧
    ([64,163,317,416] : List Nat).all
      (fun x => (66*x^4+84*x^2+1)%479 == (132*x^3+18*x)%479) = true :=
  by decide

-- Modulo 3X²−15X+20, the exact ratio (X−4)/(X−2)² is 3(X−2).
def conv (a b : List Int) (i : Nat) : Int :=
  (List.range (i+1)).foldl (fun s j => s+(a[j]?.getD 0)*(b[i-j]?.getD 0)) 0

theorem shapeRatio :
    (List.range 4).all (fun i =>
      (([-4,1] : List Int)[i]?.getD 0) - 3*conv [4,-4,1] [-2,1] i ==
         conv [20,-15,3] [1,-1] i) = true := by decide

def r240HighF : List Nat := [
  27, 23, 238, 377, 426, 64, 142, 351, 277, 320, 57, 273, 99, 418, 133, 6, 83, 164, 146, 1,
  58, 426, 216, 120, 370, 254, 203, 258, 222, 92, 124, 101, 393, 48, 96, 470, 38, 81, 427, 5,
  187, 107, 310, 426, 149, 26, 68, 48, 226, 330, 10, 136, 345, 109, 278, 205, 256, 294, 268, 446,
  356, 167, 235, 64, 203, 256, 304, 335, 394, 189, 83, 288, 393, 205, 182, 156, 48, 449, 159, 322,
  209, 332, 368, 74]

def r240HighG : List Nat := [
  115, 49, 106, 457, 236, 111, 164, 53, 398, 212, 293, 60, 158, 93, 5, 426, 178, 422, 283, 36,
  27, 166, 58, 389, 82, 478, 263, 451, 258, 35, 434, 50, 423, 403, 400, 183, 197, 192, 193, 123,
  290, 182, 270, 351, 188, 49, 44, 115, 70, 195, 341, 384, 153, 292, 130, 386, 278, 274, 336, 198,
  121, 46, 199, 217, 258, 88, 468, 216, 87, 97, 404, 271, 456, 323, 194, 70, 403, 150, 440, 280,
  13, 474, 350, 156, 364, 6, 411, 193, 190, 469, 197, 460, 151, 451, 331, 198, 439, 459, 240, 400,
  112, 94, 263, 340, 379, 225, 446, 30, 464, 353, 194, 309, 243, 163, 122, 158, 1, 65, 241, 209,
  455, 368, 16, 200, 209, 312, 101]

def r240HighURev : List Nat := [
  377, 277, 18, 154, 341, 373, 300, 146, 365, 392, 453, 412, 461, 328, 79, 357, 295, 165, 469, 49,
  433, 141, 362, 305, 328, 227, 27, 353, 432, 353, 458, 91, 459, 458, 11, 382, 317, 260, 120, 293,
  83, 102, 238, 461, 402, 206, 124, 263, 449, 97, 374, 296, 92, 212, 412, 124, 344, 92, 468, 40,
  238, 63, 97, 473, 152, 463, 76, 63, 105, 173, 440, 443, 391, 193, 295, 371, 376, 56, 439, 307,
  247, 70, 235, 243, 197, 20, 211, 333, 251, 255, 184, 165, 63, 203, 463, 137, 238, 315, 461, 98,
  344, 458, 96, 65, 314, 55, 30, 136, 80, 309, 157, 375, 147, 82, 148, 464, 229, 379, 316, 276,
  58, 425, 205, 414, 333, 11]

def r240HighVRev : List Nat := [
  383, 304, 422, 282, 46, 170, 470, 174, 39, 246, 445, 270, 252, 437, 89, 224, 281, 48, 89, 373,
  478, 425, 57, 403, 367, 52, 263, 310, 146, 275, 265, 466, 245, 176, 90, 164, 276, 223, 397, 299,
  464, 305, 70, 180, 109, 208, 450, 289, 303, 211, 228, 393, 318, 236, 331, 67, 364, 131, 33, 451,
  448, 353, 301, 450, 130, 467, 373, 134, 237, 179, 36, 229, 143, 206, 474, 456, 132, 51, 211, 363,
  109, 182, 264]

theorem r240HighLeading : leading r240HighF r240HighG 83 126 123 166 = true := by decide
theorem r240HighBlock0 : block r240HighF r240HighG r240HighURev r240HighVRev 83 126 0 26 = true := by decide
theorem r240HighBlock1 : block r240HighF r240HighG r240HighURev r240HighVRev 83 126 26 26 = true := by decide
theorem r240HighBlock2 : block r240HighF r240HighG r240HighURev r240HighVRev 83 126 52 26 = true := by decide
theorem r240HighBlock3 : block r240HighF r240HighG r240HighURev r240HighVRev 83 126 78 26 = true := by decide
theorem r240HighBlock4 : block r240HighF r240HighG r240HighURev r240HighVRev 83 126 104 26 = true := by decide
theorem r240HighBlock5 : block r240HighF r240HighG r240HighURev r240HighVRev 83 126 130 26 = true := by decide
theorem r240HighBlock6 : block r240HighF r240HighG r240HighURev r240HighVRev 83 126 156 26 = true := by decide
theorem r240HighBlock7 : block r240HighF r240HighG r240HighURev r240HighVRev 83 126 182 26 = true := by decide
theorem r240HighBlock8 : block r240HighF r240HighG r240HighURev r240HighVRev 83 126 208 1 = true := by decide

def r240LowF : List Nat := [
  189, 332, 6, 460, 61, 364, 271, 233, 441, 80, 281, 27, 458]

def r240LowG : List Nat := [
  292, 380, 27, 26, 126, 28, 350, 230, 336, 266, 153, 369, 42, 398, 297, 345, 177, 339, 313, 44,
  24, 176, 436, 272, 179, 176, 185, 169, 478, 22, 67, 349, 314, 70, 30, 285, 112, 273, 427, 183,
  326, 287, 181, 275, 408]

def r240LowURev : List Nat := [
  261, 235, 80, 223, 85, 393, 194, 302, 386, 352, 228, 124, 31, 416, 254, 238, 246, 160, 366, 408,
  285, 331, 314, 213, 447, 204, 97, 368, 251, 346, 416, 96, 272, 441, 367, 103, 81, 30, 175, 176,
  89, 233, 287, 163]

def r240LowVRev : List Nat := [
  24, 35, 189, 2, 35, 372, 437, 181, 330, 201, 237, 134]

theorem r240LowLeading : leading r240LowF r240LowG 12 44 114 452 = true := by decide
theorem r240LowBlock0 : block r240LowF r240LowG r240LowURev r240LowVRev 12 44 0 26 = true := by decide
theorem r240LowBlock1 : block r240LowF r240LowG r240LowURev r240LowVRev 12 44 26 26 = true := by decide
theorem r240LowBlock2 : block r240LowF r240LowG r240LowURev r240LowVRev 12 44 52 4 = true := by decide

def r64HighF : List Nat := [
  288, 132, 19, 101, 291, 340, 461, 389, 192, 153, 93, 252, 120, 468, 59, 142, 365, 227, 472, 326,
  241, 374, 219, 150, 308, 418, 153, 179, 376, 115, 463, 213, 273, 122, 424, 104, 1, 332, 390, 381,
  370, 23, 218, 226, 472, 382, 19, 266, 276, 424, 38, 446, 76, 119, 217, 248, 326, 262, 403, 341,
  149, 262, 243, 245, 359, 68, 372, 140, 226, 362, 438, 424, 406, 432, 467, 423, 254, 344, 261, 382,
  308, 195, 180, 74]

def r64HighG : List Nat := [
  89, 211, 333, 339, 264, 377, 117, 164, 423, 262, 192, 369, 211, 293, 79, 334, 435, 309, 363, 145,
  339, 37, 64, 235, 272, 262, 425, 351, 382, 99, 388, 43, 300, 240, 178, 321, 43, 350, 113, 143,
  251, 16, 188, 425, 248, 436, 87, 303, 175, 424, 356, 104, 75, 187, 180, 211, 443, 195, 130, 297,
  17, 401, 6, 458, 432, 297, 136, 412, 355, 141, 145, 203, 280, 15, 327, 93, 90, 432, 342, 369,
  107, 149, 24, 280, 474, 16, 197, 224, 218, 278, 55, 369, 95, 378, 194, 476, 301, 88, 137, 298,
  303, 447, 205, 154, 379, 133, 268, 30, 273, 323, 463, 473, 99, 427, 50, 259, 124, 193, 213, 36,
  138, 150, 374, 257, 96, 392, 463]

def r64HighURev : List Nat := [
  268, 116, 105, 197, 444, 132, 20, 440, 474, 411, 172, 204, 215, 147, 309, 340, 306, 352, 139, 160,
  238, 99, 380, 429, 271, 104, 353, 389, 82, 372, 444, 207, 391, 470, 189, 195, 258, 450, 430, 142,
  274, 261, 421, 229, 3, 387, 232, 75, 119, 358, 194, 409, 237, 438, 51, 69, 321, 65, 293, 324,
  412, 457, 372, 303, 186, 407, 39, 468, 455, 412, 404, 449, 321, 382, 200, 302, 467, 0, 103, 454,
  167, 23, 64, 316, 197, 154, 191, 149, 467, 371, 35, 325, 324, 147, 386, 220, 169, 329, 146, 44,
  299, 91, 192, 316, 148, 212, 41, 456, 306, 24, 396, 233, 475, 424, 252, 190, 105, 186, 419, 179,
  449, 353, 28, 132, 390, 347]

def r64HighVRev : List Nat := [
  42, 30, 236, 333, 341, 404, 297, 274, 167, 113, 35, 446, 448, 349, 395, 412, 226, 254, 315, 51,
  419, 66, 316, 382, 249, 279, 312, 15, 355, 124, 283, 427, 347, 296, 476, 299, 172, 15, 300, 110,
  52, 352, 287, 370, 101, 391, 291, 322, 128, 49, 160, 378, 44, 413, 119, 106, 151, 281, 445, 395,
  105, 140, 345, 143, 346, 289, 295, 325, 165, 201, 318, 397, 192, 49, 202, 304, 398, 289, 278, 429,
  383, 12, 115]

theorem r64HighLeading : leading r64HighF r64HighG 83 126 123 449 = true := by decide
theorem r64HighBlock0 : block r64HighF r64HighG r64HighURev r64HighVRev 83 126 0 26 = true := by decide
theorem r64HighBlock1 : block r64HighF r64HighG r64HighURev r64HighVRev 83 126 26 26 = true := by decide
theorem r64HighBlock2 : block r64HighF r64HighG r64HighURev r64HighVRev 83 126 52 26 = true := by decide
theorem r64HighBlock3 : block r64HighF r64HighG r64HighURev r64HighVRev 83 126 78 26 = true := by decide
theorem r64HighBlock4 : block r64HighF r64HighG r64HighURev r64HighVRev 83 126 104 26 = true := by decide
theorem r64HighBlock5 : block r64HighF r64HighG r64HighURev r64HighVRev 83 126 130 26 = true := by decide
theorem r64HighBlock6 : block r64HighF r64HighG r64HighURev r64HighVRev 83 126 156 26 = true := by decide
theorem r64HighBlock7 : block r64HighF r64HighG r64HighURev r64HighVRev 83 126 182 26 = true := by decide
theorem r64HighBlock8 : block r64HighF r64HighG r64HighURev r64HighVRev 83 126 208 1 = true := by decide

def r64LowF : List Nat := [
  50, 41, 272, 40, 136, 91, 270, 254, 200, 75, 329, 8, 458]

def r64LowG : List Nat := [
  393, 67, 438, 191, 316, 280, 457, 56, 459, 449, 461, 155, 456, 165, 440, 139, 476, 56, 286, 9,
  134, 301, 181, 470, 118, 356, 339, 375, 192, 96, 450, 105, 69, 424, 396, 373, 233, 15, 228, 126,
  170, 200, 392, 46, 408]

def r64LowURev : List Nat := [
  10, 191, 10, 393, 25, 349, 457, 72, 85, 293, 332, 69, 256, 311, 2, 337, 169, 157, 459, 367,
  26, 277, 199, 31, 475, 43, 428, 21, 397, 75, 290, 213, 410, 64, 58, 175, 66, 457, 310, 9,
  38, 154, 282, 204]

def r64LowVRev : List Nat := [
  78, 319, 176, 467, 352, 215, 282, 151, 318, 415, 449, 191]

theorem r64LowLeading : leading r64LowF r64LowG 12 44 114 452 = true := by decide
theorem r64LowBlock0 : block r64LowF r64LowG r64LowURev r64LowVRev 12 44 0 26 = true := by decide
theorem r64LowBlock1 : block r64LowF r64LowG r64LowURev r64LowVRev 12 44 26 26 = true := by decide
theorem r64LowBlock2 : block r64LowF r64LowG r64LowURev r64LowVRev 12 44 52 4 = true := by decide

def r163HighF : List Nat := [
  54, 430, 201, 298, 100, 291, 231, 196, 136, 140, 227, 313, 253, 390, 241, 114, 195, 63, 309, 326,
  196, 138, 212, 451, 28, 387, 188, 472, 298, 345, 36, 228, 63, 265, 68, 210, 32, 123, 432, 176,
  447, 401, 385, 397, 16, 136, 451, 459, 269, 241, 471, 57, 132, 301, 213, 183, 235, 428, 1, 436,
  429, 413, 306, 123, 396, 390, 145, 296, 163, 97, 66, 446, 458, 104, 249, 140, 63, 7, 315, 440,
  43, 86, 166, 74]

def r163HighG : List Nat := [
  267, 280, 267, 71, 459, 91, 425, 132, 393, 447, 171, 55, 343, 28, 200, 112, 444, 175, 81, 52,
  424, 133, 247, 387, 140, 86, 212, 128, 314, 291, 334, 455, 11, 302, 245, 42, 130, 63, 252, 367,
  216, 178, 420, 403, 69, 242, 217, 153, 282, 134, 231, 14, 328, 406, 352, 112, 74, 211, 262, 128,
  228, 244, 269, 391, 261, 72, 284, 146, 54, 55, 442, 303, 159, 460, 464, 383, 113, 286, 79, 203,
  171, 354, 235, 76, 342, 387, 354, 346, 27, 164, 477, 410, 132, 360, 203, 120, 7, 159, 126, 403,
  292, 352, 132, 152, 426, 18, 7, 335, 465, 401, 51, 393, 331, 478, 314, 1, 24, 471, 446, 52,
  203, 132, 325, 188, 127, 113, 232]

def r163HighURev : List Nat := [
  405, 186, 235, 153, 149, 95, 277, 344, 460, 158, 179, 79, 234, 360, 96, 471, 68, 443, 277, 374,
  116, 470, 233, 27, 2, 147, 338, 140, 425, 30, 429, 235, 107, 427, 221, 294, 424, 243, 134, 199,
  345, 365, 170, 52, 69, 184, 89, 396, 172, 140, 172, 179, 417, 454, 170, 356, 131, 285, 388, 66,
  355, 331, 227, 249, 465, 38, 256, 262, 401, 165, 345, 373, 122, 263, 107, 95, 186, 233, 252, 268,
  204, 324, 408, 313, 73, 96, 474, 298, 69, 386, 389, 392, 112, 33, 172, 58, 46, 146, 407, 375,
  301, 201, 401, 215, 156, 427, 30, 102, 208, 232, 414, 152, 36, 146, 266, 277, 164, 283, 441, 400,
  201, 282, 159, 393, 154, 377]

def r163HighVRev : List Nat := [
  164, 401, 387, 467, 57, 447, 335, 403, 111, 180, 170, 167, 45, 362, 416, 72, 27, 416, 229, 51,
  352, 64, 141, 29, 44, 38, 259, 409, 186, 225, 386, 109, 155, 249, 4, 82, 291, 112, 33, 43,
  132, 54, 20, 128, 355, 153, 365, 96, 133, 298, 0, 145, 173, 426, 112, 286, 206, 397, 168, 316,
  43, 361, 202, 169, 237, 303, 454, 127, 440, 378, 359, 464, 59, 67, 279, 14, 156, 6, 158, 430,
  24, 442, 270]

theorem r163HighLeading : leading r163HighF r163HighG 83 126 123 415 = true := by decide
theorem r163HighBlock0 : block r163HighF r163HighG r163HighURev r163HighVRev 83 126 0 26 = true := by decide
theorem r163HighBlock1 : block r163HighF r163HighG r163HighURev r163HighVRev 83 126 26 26 = true := by decide
theorem r163HighBlock2 : block r163HighF r163HighG r163HighURev r163HighVRev 83 126 52 26 = true := by decide
theorem r163HighBlock3 : block r163HighF r163HighG r163HighURev r163HighVRev 83 126 78 26 = true := by decide
theorem r163HighBlock4 : block r163HighF r163HighG r163HighURev r163HighVRev 83 126 104 26 = true := by decide
theorem r163HighBlock5 : block r163HighF r163HighG r163HighURev r163HighVRev 83 126 130 26 = true := by decide
theorem r163HighBlock6 : block r163HighF r163HighG r163HighURev r163HighVRev 83 126 156 26 = true := by decide
theorem r163HighBlock7 : block r163HighF r163HighG r163HighURev r163HighVRev 83 126 182 26 = true := by decide
theorem r163HighBlock8 : block r163HighF r163HighG r163HighURev r163HighVRev 83 126 208 1 = true := by decide

def r163LowF : List Nat := [
  105, 261, 65, 220, 64, 471, 54, 104, 94, 186, 25, 348, 458]

def r163LowG : List Nat := [
  44, 234, 304, 29, 242, 104, 33, 466, 152, 161, 54, 401, 353, 125, 45, 348, 235, 103, 470, 249,
  208, 235, 100, 463, 427, 250, 150, 295, 75, 280, 90, 218, 397, 33, 138, 303, 106, 422, 5, 141,
  430, 407, 285, 85, 408]

def r163LowURev : List Nat := [
  282, 193, 1, 432, 53, 343, 200, 382, 144, 371, 316, 223, 130, 341, 272, 138, 39, 75, 179, 367,
  396, 319, 247, 429, 294, 141, 369, 27, 125, 218, 262, 365, 304, 214, 204, 426, 104, 381, 14, 333,
  238, 365, 105, 284]

def r163LowVRev : List Nat := [
  92, 5, 469, 403, 103, 92, 326, 129, 232, 400, 371, 117]

theorem r163LowLeading : leading r163LowF r163LowG 12 44 114 452 = true := by decide
theorem r163LowBlock0 : block r163LowF r163LowG r163LowURev r163LowVRev 12 44 0 26 = true := by decide
theorem r163LowBlock1 : block r163LowF r163LowG r163LowURev r163LowVRev 12 44 26 26 = true := by decide
theorem r163LowBlock2 : block r163LowF r163LowG r163LowURev r163LowVRev 12 44 52 4 = true := by decide

def r317HighF : List Nat := [
  460, 167, 238, 359, 303, 436, 273, 373, 33, 381, 123, 236, 449, 451, 365, 173, 226, 214, 91, 416,
  445, 305, 249, 455, 71, 148, 286, 18, 115, 8, 259, 302, 207, 380, 266, 111, 151, 289, 393, 367,
  192, 177, 333, 459, 381, 147, 201, 379, 19, 198, 347, 273, 104, 210, 437, 341, 431, 325, 101, 309,
  21, 48, 328, 450, 225, 8, 204, 416, 245, 237, 151, 223, 95, 303, 441, 341, 94, 464, 264, 159,
  345, 435, 91, 74]

def r317HighG : List Nat := [
  148, 155, 404, 256, 387, 470, 152, 147, 194, 292, 259, 135, 50, 112, 23, 182, 256, 51, 109, 296,
  91, 13, 116, 17, 300, 108, 47, 167, 371, 60, 216, 284, 333, 308, 388, 342, 477, 257, 391, 73,
  65, 246, 306, 424, 189, 44, 381, 42, 231, 288, 421, 180, 414, 375, 410, 29, 292, 225, 49, 46,
  381, 166, 56, 291, 127, 125, 364, 132, 290, 5, 122, 130, 473, 196, 281, 62, 466, 181, 184, 297,
  162, 183, 355, 419, 478, 447, 45, 80, 411, 111, 38, 72, 40, 371, 445, 344, 178, 303, 88, 115,
  307, 153, 66, 175, 175, 417, 297, 401, 343, 172, 433, 241, 175, 8, 275, 451, 430, 371, 425, 66,
  346, 417, 371, 375, 265, 286, 149]

def r317HighURev : List Nat := [
  464, 378, 380, 223, 229, 275, 82, 417, 10, 0, 416, 61, 336, 409, 143, 165, 86, 133, 345, 83,
  101, 176, 370, 322, 8, 9, 103, 27, 225, 291, 472, 429, 10, 452, 147, 413, 315, 125, 169, 315,
  292, 112, 213, 7, 55, 240, 200, 209, 246, 314, 335, 174, 80, 316, 339, 224, 279, 346, 474, 210,
  137, 466, 140, 225, 35, 351, 205, 357, 469, 115, 274, 471, 264, 347, 417, 155, 337, 434, 296, 72,
  271, 234, 327, 454, 367, 159, 97, 9, 1, 94, 412, 391, 303, 181, 9, 436, 221, 310, 312, 229,
  73, 287, 317, 477, 234, 318, 89, 211, 214, 468, 376, 288, 382, 296, 424, 271, 309, 414, 71, 2,
  291, 240, 307, 41, 295, 239]

def r317HighVRev : List Nat := [
  345, 114, 142, 437, 257, 169, 183, 28, 283, 29, 178, 416, 397, 444, 201, 371, 40, 353, 230, 283,
  126, 132, 437, 478, 145, 417, 401, 284, 347, 264, 293, 240, 42, 385, 263, 47, 460, 378, 432, 332,
  175, 319, 426, 66, 295, 132, 398, 425, 341, 278, 468, 454, 186, 387, 58, 296, 224, 11, 35, 103,
  437, 137, 364, 254, 29, 14, 165, 250, 57, 100, 208, 406, 179, 385, 431, 275, 120, 29, 24, 452,
  57, 310, 76]

theorem r317HighLeading : leading r317HighF r317HighG 83 126 123 434 = true := by decide
theorem r317HighBlock0 : block r317HighF r317HighG r317HighURev r317HighVRev 83 126 0 26 = true := by decide
theorem r317HighBlock1 : block r317HighF r317HighG r317HighURev r317HighVRev 83 126 26 26 = true := by decide
theorem r317HighBlock2 : block r317HighF r317HighG r317HighURev r317HighVRev 83 126 52 26 = true := by decide
theorem r317HighBlock3 : block r317HighF r317HighG r317HighURev r317HighVRev 83 126 78 26 = true := by decide
theorem r317HighBlock4 : block r317HighF r317HighG r317HighURev r317HighVRev 83 126 104 26 = true := by decide
theorem r317HighBlock5 : block r317HighF r317HighG r317HighURev r317HighVRev 83 126 130 26 = true := by decide
theorem r317HighBlock6 : block r317HighF r317HighG r317HighURev r317HighVRev 83 126 156 26 = true := by decide
theorem r317HighBlock7 : block r317HighF r317HighG r317HighURev r317HighVRev 83 126 182 26 = true := by decide
theorem r317HighBlock8 : block r317HighF r317HighG r317HighURev r317HighVRev 83 126 208 1 = true := by decide

def r317LowF : List Nat := [
  124, 133, 416, 155, 127, 117, 60, 14, 382, 239, 276, 185, 458]

def r317LowG : List Nat := [
  424, 134, 355, 396, 30, 379, 48, 395, 285, 50, 62, 95, 161, 392, 380, 45, 44, 32, 97, 171,
  75, 244, 178, 369, 165, 293, 61, 157, 452, 387, 103, 289, 456, 74, 458, 285, 306, 131, 182, 364,
  56, 62, 132, 465, 408]

def r317LowURev : List Nat := [
  110, 206, 119, 106, 29, 402, 323, 363, 196, 382, 265, 156, 271, 429, 469, 41, 406, 123, 184, 68,
  343, 37, 378, 350, 158, 236, 66, 5, 286, 167, 250, 352, 284, 355, 396, 326, 463, 378, 301, 373,
  255, 259, 348, 347]

def r317LowVRev : List Nat := [
  379, 70, 156, 207, 223, 401, 387, 126, 288, 368, 307, 103]

theorem r317LowLeading : leading r317LowF r317LowG 12 44 114 452 = true := by decide
theorem r317LowBlock0 : block r317LowF r317LowG r317LowURev r317LowVRev 12 44 0 26 = true := by decide
theorem r317LowBlock1 : block r317LowF r317LowG r317LowURev r317LowVRev 12 44 26 26 = true := by decide
theorem r317LowBlock2 : block r317LowF r317LowG r317LowURev r317LowVRev 12 44 52 4 = true := by decide

def r416HighF : List Nat := [
  200, 271, 399, 197, 181, 135, 88, 343, 426, 224, 75, 255, 220, 341, 108, 127, 168, 400, 264, 50,
  212, 273, 465, 148, 436, 33, 288, 7, 199, 339, 236, 220, 448, 123, 265, 309, 254, 73, 376, 419,
  382, 408, 345, 6, 175, 342, 366, 185, 384, 475, 426, 272, 302, 216, 173, 445, 349, 213, 423, 296,
  132, 266, 169, 144, 203, 34, 55, 200, 62, 42, 333, 238, 155, 52, 6, 6, 383, 420, 225, 388,
  139, 240, 77, 74]

def r416HighG : List Nat := [
  472, 272, 138, 31, 364, 75, 132, 57, 388, 47, 273, 382, 424, 167, 140, 15, 84, 358, 152, 176,
  452, 381, 420, 424, 131, 388, 343, 215, 8, 144, 235, 128, 75, 474, 377, 254, 82, 214, 445, 265,
  316, 375, 466, 93, 374, 249, 378, 189, 23, 315, 320, 45, 375, 245, 386, 301, 17, 348, 213, 206,
  124, 141, 68, 236, 159, 359, 441, 305, 299, 210, 323, 357, 445, 322, 194, 16, 346, 291, 472, 385,
  153, 120, 168, 14, 346, 341, 262, 133, 289, 85, 195, 201, 33, 454, 424, 80, 102, 1, 268, 119,
  36, 29, 188, 342, 89, 167, 478, 277, 428, 391, 301, 168, 73, 174, 423, 67, 362, 406, 255, 360,
  300, 270, 404, 143, 119, 118, 171]

def r416HighURev : List Nat := [
  394, 153, 90, 460, 189, 405, 360, 437, 92, 90, 108, 415, 447, 456, 115, 367, 31, 17, 60, 69,
  392, 130, 264, 139, 367, 379, 247, 274, 187, 69, 321, 253, 336, 190, 212, 275, 352, 472, 228, 249,
  150, 286, 303, 120, 182, 405, 69, 293, 38, 96, 39, 50, 253, 340, 34, 187, 143, 415, 27, 402,
  321, 177, 197, 236, 138, 5, 334, 70, 20, 14, 104, 347, 346, 12, 419, 437, 429, 14, 425, 274,
  96, 403, 161, 36, 273, 298, 331, 193, 12, 382, 124, 214, 106, 85, 248, 110, 250, 374, 325, 201,
  406, 61, 83, 173, 61, 344, 458, 148, 94, 147, 469, 381, 111, 198, 342, 16, 222, 253, 446, 307,
  292, 241, 293, 146, 51, 4]

def r416HighVRev : List Nat := [
  76, 351, 299, 11, 141, 148, 329, 314, 438, 447, 203, 175, 435, 33, 466, 388, 21, 90, 394, 171,
  419, 102, 191, 449, 392, 99, 315, 206, 180, 264, 362, 24, 78, 150, 284, 316, 312, 91, 150, 324,
  31, 391, 203, 406, 315, 10, 31, 231, 415, 62, 68, 407, 125, 345, 469, 143, 107, 232, 98, 123,
  394, 386, 124, 197, 116, 285, 179, 44, 356, 39, 435, 287, 91, 254, 119, 378, 83, 29, 32, 146,
  333, 6, 251]

theorem r416HighLeading : leading r416HighF r416HighG 83 126 123 465 = true := by decide
theorem r416HighBlock0 : block r416HighF r416HighG r416HighURev r416HighVRev 83 126 0 26 = true := by decide
theorem r416HighBlock1 : block r416HighF r416HighG r416HighURev r416HighVRev 83 126 26 26 = true := by decide
theorem r416HighBlock2 : block r416HighF r416HighG r416HighURev r416HighVRev 83 126 52 26 = true := by decide
theorem r416HighBlock3 : block r416HighF r416HighG r416HighURev r416HighVRev 83 126 78 26 = true := by decide
theorem r416HighBlock4 : block r416HighF r416HighG r416HighURev r416HighVRev 83 126 104 26 = true := by decide
theorem r416HighBlock5 : block r416HighF r416HighG r416HighURev r416HighVRev 83 126 130 26 = true := by decide
theorem r416HighBlock6 : block r416HighF r416HighG r416HighURev r416HighVRev 83 126 156 26 = true := by decide
theorem r416HighBlock7 : block r416HighF r416HighG r416HighURev r416HighVRev 83 126 182 26 = true := by decide
theorem r416HighBlock8 : block r416HighF r416HighG r416HighURev r416HighVRev 83 126 208 1 = true := by decide

def r416LowF : List Nat := [
  177, 457, 297, 33, 59, 1, 402, 244, 378, 228, 150, 46, 458]

def r416LowG : List Nat := [
  134, 239, 267, 122, 280, 356, 171, 47, 442, 203, 77, 199, 172, 209, 289, 271, 210, 470, 320, 122,
  238, 59, 256, 213, 389, 175, 8, 219, 186, 161, 268, 202, 188, 447, 139, 39, 161, 59, 402, 390,
  461, 236, 316, 25, 408]

def r416LowURev : List Nat := [
  114, 432, 365, 456, 367, 159, 252, 181, 80, 448, 258, 194, 338, 277, 6, 255, 451, 430, 143, 375,
  346, 428, 312, 27, 14, 317, 287, 338, 131, 69, 372, 244, 121, 191, 154, 38, 421, 105, 101, 407,
  472, 112, 91, 98]

def r416LowVRev : List Nat := [
  27, 131, 235, 31, 383, 466, 241, 192, 125, 331, 213, 203]

theorem r416LowLeading : leading r416LowF r416LowG 12 44 114 452 = true := by decide
theorem r416LowBlock0 : block r416LowF r416LowG r416LowURev r416LowVRev 12 44 0 26 = true := by decide
theorem r416LowBlock1 : block r416LowF r416LowG r416LowURev r416LowVRev 12 44 26 26 = true := by decide
theorem r416LowBlock2 : block r416LowF r416LowG r416LowURev r416LowVRev 12 44 52 4 = true := by decide

-- Each product has degree below the sum of the two checked degrees.
end ERK12.FiveHeadNinthDonorOffCubic
