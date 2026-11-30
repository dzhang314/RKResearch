module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantOriginMonomial

open Lean.Grind

def powStep (p : Int) : Nat → Int → Nat → Int
  | 0, _, _ => 1
  | n+1, a, e =>
    if e = 0 then 1 else
    ((if e % 2 = 1 then a else 1) * powStep p n (a*a % p) (e/2)) % p

def pow (p a : Int) (e : Nat) : Int := powStep p 20 (a % p) e

def inv (p x : Int) : Int := pow p x (p-2).toNat

def coeff (f : List Int) (j : Nat) : Int := f[j]?.getD 0

def trim (f : List Int) : List Int := (f.reverse.dropWhile (· == 0)).reverse

def polyAdd (p : Int) (f g : List Int) : List Int :=
  trim ((List.range (max f.length g.length)).map fun i => (coeff f i+coeff g i) % p)

def scale (p : Int) (f : List Int) (c : Int) : List Int := trim (f.map (fun x => c*x % p))

def sub (p : Int) (f g : List Int) : List Int := polyAdd p f (scale p g (-1))

def remFuel (p : Int) (g : List Int) (ig : Int) : Nat → List Int → List Int
  | 0, f => f
  | n+1, f =>
    if f.isEmpty || f.length < g.length then f else
      let r := ig * f.getLastD 0 % p
      remFuel p g ig n (sub p f (List.replicate (f.length-g.length) 0 ++ scale p g r))

def gcdFuel (p : Int) : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | n+1, f, g =>
    if g.isEmpty then f else
      gcdFuel p n g (remFuel p g (inv p (g.getLastD 0)) (f.length+1) f)

def data1237 : List (List (List Int)) := [[[577, 396, 898, 121, 594, 1226, 69, 809, 1151, 1082, 259, 221, 125, 143, 995, 1189, 451, 589, 1013, 544, 1048, 369, 53, 111, 762, 1227, 356, 885, 511, 479, 1180, 145, 527, 759, 464, 240, 161, 1214, 719, 842, 203, 637, 705, 101, 90, 1003, 1149, 455, 1177, 385], [8, 182, 134, 748, 847, 61, 624, 141, 442, 341, 475, 993, 669, 845, 285, 991, 379, 243, 163, 632, 716, 670, 366, 1217, 298, 133, 594, 515, 560, 991, 695, 549, 544, 1177, 959, 48, 18, 508, 458, 1071, 269, 1088, 1158, 1052, 898, 436, 888, 1050, 3, 796, 330, 370], [27, 429, 1037, 1028, 669, 1064, 193, 1235, 31, 457, 792, 68, 1159, 279, 358, 132, 329, 1134, 83, 667, 561, 508, 565, 529, 453, 1095, 832, 262, 173, 232, 417, 1013, 866, 760, 1023, 263, 28, 849, 375, 339, 958, 885, 854, 359, 620, 1124, 949, 349, 1129, 627, 772]], [[1001, 768, 436, 1134, 71, 620, 528, 838, 190, 438, 1175, 844, 593, 176, 679, 151, 432, 856, 1227, 240, 160, 591, 476, 132, 586, 1109, 1179, 238, 592, 851, 457, 300, 984, 1208, 442, 1110, 20, 81, 1131, 420, 349, 288, 27, 506, 462, 856, 1046, 94], [693, 810, 72, 712, 756, 841, 1111, 647, 271, 2, 669, 188, 259, 20, 259, 870, 950, 1041, 321, 594, 567, 1136, 1175, 115, 145, 100, 381, 636, 715, 713, 790, 166, 469, 23, 403, 986, 538, 1223, 357, 917, 371, 209, 757, 157, 773, 809, 707, 1157, 675, 868, 980, 1091, 223, 385], [138, 218, 1051, 404, 659, 1201, 665, 126, 1114, 167, 1212, 1140, 390, 424, 415, 143, 801, 1120, 568, 686, 606, 751, 282, 806, 30, 1153, 670, 1208, 786, 1177, 132, 1144, 1045, 635, 829, 921, 893, 92, 840, 720, 1222, 106, 338, 755, 694, 472, 463, 690, 955, 703]], [[453, 746, 134, 1114, 248, 625, 828, 699, 485, 1035, 259, 1161, 852, 345, 972, 1043, 1028, 339, 458, 675, 871, 815, 487, 737, 458, 312, 546, 1160, 810, 388, 839, 129, 1147, 26, 309, 568, 495, 406, 1121, 705, 651, 343, 238, 1030, 549, 587], [105, 622, 1191, 1135, 45, 1032, 41, 341, 453, 524, 998, 472, 1149, 1204, 1190, 423, 928, 1216, 782, 275, 1183, 566, 915, 771, 527, 505, 1011, 305, 111, 983, 73, 392, 304, 171, 425, 734, 552, 69, 601, 744, 379, 405, 548, 379, 1188, 735, 326, 388, 417, 1123, 703], [480, 119, 1136, 993, 541, 852, 233, 93, 80, 1124, 404, 1236, 230, 111, 597, 1163, 917, 267, 29, 1142, 742, 556, 101, 1019, 504, 654, 579, 602, 536, 644, 449, 714, 665, 391, 974, 1016, 769, 1182, 1178, 1058, 507, 689, 1108, 1221, 319, 505]]]

def caseGuard (f : List (List Int)) (lens : List Nat) : Bool :=
  let a := f[0]?.getD []
  let b := f[1]?.getD []
  let c := f[2]?.getD []
  f.map List.length == lens &&
  !a.isEmpty && !b.isEmpty && !c.isEmpty &&
  (a.getLastD 0 != 0) && (b.getLastD 0 != 0) && (c.getLastD 0 != 0) &&
  (gcdFuel 1237 60 (gcdFuel 1237 60 a b) c).length == 1

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem firstMonomial : caseGuard (data1237[0]?.getD []) [50,52,51] = true := by decide
theorem secondMonomial : caseGuard (data1237[1]?.getD []) [48,54,50] = true := by decide
theorem thirdMonomial : caseGuard (data1237[2]?.getD []) [46,51,46] = true := by decide

end RKResearch.DIRK14.M5InvariantOriginMonomial

#print axioms RKResearch.DIRK14.M5InvariantOriginMonomial.firstMonomial
#print axioms RKResearch.DIRK14.M5InvariantOriginMonomial.secondMonomial
#print axioms RKResearch.DIRK14.M5InvariantOriginMonomial.thirdMonomial
