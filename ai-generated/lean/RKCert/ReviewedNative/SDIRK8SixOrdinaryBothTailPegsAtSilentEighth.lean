module

public import Init

/-! Six ordinary occupied clocks cannot put both endpoint labels among the first four nonfirst stages. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SixOrdinaryBothTailPegsAtSilentEighth
set_option maxRecDepth 50000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^32)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 14 ∧ h.length ≤ 14 ∧ u.length ≤ 14 ∧ v.length ≤ 14 ∧ a.length ≤ 28) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^32)) && decide (28*(p-1)^2 < 2^32) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
def arithmeticLast2Ninth4At1031f : List Nat := [801, 239, 1]
def arithmeticLast2Ninth4At1031h : List Nat := [115, 950]
def arithmeticLast2Ninth4At1031u : List Nat := [960]
def arithmeticLast2Ninth4At1031v : List Nat := [118, 661]
def arithmeticLast2Ninth4At1031a : List Nat := [759, 405, 610]
theorem arithmeticLast2Ninth4At1031 : gate 1031 arithmeticLast2Ninth4At1031f arithmeticLast2Ninth4At1031h arithmeticLast2Ninth4At1031u arithmeticLast2Ninth4At1031v arithmeticLast2Ninth4At1031a = true := by decide
def arithmeticLast2Ninth4At1129f : List Nat := [935, 596, 1]
def arithmeticLast2Ninth4At1129h : List Nat := [352, 327]
def arithmeticLast2Ninth4At1129u : List Nat := [117]
def arithmeticLast2Ninth4At1129v : List Nat := [722, 10]
def arithmeticLast2Ninth4At1129a : List Nat := [322, 274, 3]
theorem arithmeticLast2Ninth4At1129 : gate 1129 arithmeticLast2Ninth4At1129f arithmeticLast2Ninth4At1129h arithmeticLast2Ninth4At1129u arithmeticLast2Ninth4At1129v arithmeticLast2Ninth4At1129a = true := by decide
def arithmeticLast2Ninth5At1031f : List Nat := [563, 430, 1]
def arithmeticLast2Ninth5At1031h : List Nat := [279, 102]
def arithmeticLast2Ninth5At1031u : List Nat := [730]
def arithmeticLast2Ninth5At1031v : List Nat := [685, 195]
def arithmeticLast2Ninth5At1031a : List Nat := [584, 425, 20]
theorem arithmeticLast2Ninth5At1031 : gate 1031 arithmeticLast2Ninth5At1031f arithmeticLast2Ninth5At1031h arithmeticLast2Ninth5At1031u arithmeticLast2Ninth5At1031v arithmeticLast2Ninth5At1031a = true := by decide
def arithmeticLast2Ninth5At1129f : List Nat := [921, 404, 1]
def arithmeticLast2Ninth5At1129h : List Nat := [524, 807]
def arithmeticLast2Ninth5At1129u : List Nat := [874]
def arithmeticLast2Ninth5At1129v : List Nat := [543, 164]
def arithmeticLast2Ninth5At1129a : List Nat := [965, 777, 118]
theorem arithmeticLast2Ninth5At1129 : gate 1129 arithmeticLast2Ninth5At1129f arithmeticLast2Ninth5At1129h arithmeticLast2Ninth5At1129u arithmeticLast2Ninth5At1129v arithmeticLast2Ninth5At1129a = true := by decide
def arithmeticLast3Ninth4At1031f : List Nat := [189, 99, 1]
def arithmeticLast3Ninth4At1031h : List Nat := [889, 195]
def arithmeticLast3Ninth4At1031u : List Nat := [282]
def arithmeticLast3Ninth4At1031v : List Nat := [1007, 62]
def arithmeticLast3Ninth4At1031a : List Nat := [920, 271, 12]
theorem arithmeticLast3Ninth4At1031 : gate 1031 arithmeticLast3Ninth4At1031f arithmeticLast3Ninth4At1031h arithmeticLast3Ninth4At1031u arithmeticLast3Ninth4At1031v arithmeticLast3Ninth4At1031a = true := by decide
def arithmeticLast3Ninth4At1129f : List Nat := [952, 128, 1]
def arithmeticLast3Ninth4At1129h : List Nat := [446, 275]
def arithmeticLast3Ninth4At1129u : List Nat := [473]
def arithmeticLast3Ninth4At1129v : List Nat := [775, 766]
def arithmeticLast3Ninth4At1129a : List Nat := [705, 545, 187]
theorem arithmeticLast3Ninth4At1129 : gate 1129 arithmeticLast3Ninth4At1129f arithmeticLast3Ninth4At1129h arithmeticLast3Ninth4At1129u arithmeticLast3Ninth4At1129v arithmeticLast3Ninth4At1129a = true := by decide
def arithmeticLast3Ninth5At1031f : List Nat := [746, 33, 1]
def arithmeticLast3Ninth5At1031h : List Nat := [709, 949]
def arithmeticLast3Ninth5At1031u : List Nat := [463]
def arithmeticLast3Ninth5At1031v : List Nat := [967, 496]
def arithmeticLast3Ninth5At1031a : List Nat := [1000, 1246, 457]
theorem arithmeticLast3Ninth5At1031 : gate 1031 arithmeticLast3Ninth5At1031f arithmeticLast3Ninth5At1031h arithmeticLast3Ninth5At1031u arithmeticLast3Ninth5At1031v arithmeticLast3Ninth5At1031a = true := by decide
def arithmeticLast3Ninth5At1129f : List Nat := [382, 878, 1]
def arithmeticLast3Ninth5At1129h : List Nat := [378, 70]
def arithmeticLast3Ninth5At1129u : List Nat := [518]
def arithmeticLast3Ninth5At1129v : List Nat := [949, 670]
def arithmeticLast3Ninth5At1129a : List Nat := [493, 686, 42]
theorem arithmeticLast3Ninth5At1129 : gate 1129 arithmeticLast3Ninth5At1129f arithmeticLast3Ninth5At1129h arithmeticLast3Ninth5At1129u arithmeticLast3Ninth5At1129v arithmeticLast3Ninth5At1129a = true := by decide
def arithmeticLast4Ninth2At1031f : List Nat := [34, 659, 1]
def arithmeticLast4Ninth2At1031h : List Nat := [375, 326]
def arithmeticLast4Ninth2At1031u : List Nat := [989]
def arithmeticLast4Ninth2At1031v : List Nat := [254, 873]
def arithmeticLast4Ninth2At1031a : List Nat := [125, 1030, 277]
theorem arithmeticLast4Ninth2At1031 : gate 1031 arithmeticLast4Ninth2At1031f arithmeticLast4Ninth2At1031h arithmeticLast4Ninth2At1031u arithmeticLast4Ninth2At1031v arithmeticLast4Ninth2At1031a = true := by decide
def arithmeticLast4Ninth2At1129f : List Nat := [961, 354, 1]
def arithmeticLast4Ninth2At1129h : List Nat := [650, 1068]
def arithmeticLast4Ninth2At1129u : List Nat := [518]
def arithmeticLast4Ninth2At1129v : List Nat := [351, 27]
def arithmeticLast4Ninth2At1129a : List Nat := [643, 510, 26]
theorem arithmeticLast4Ninth2At1129 : gate 1129 arithmeticLast4Ninth2At1129f arithmeticLast4Ninth2At1129h arithmeticLast4Ninth2At1129u arithmeticLast4Ninth2At1129v arithmeticLast4Ninth2At1129a = true := by decide
def arithmeticLast4Ninth3At1031f : List Nat := [39, 767, 1]
def arithmeticLast4Ninth3At1031h : List Nat := [291, 198]
def arithmeticLast4Ninth3At1031u : List Nat := [474]
def arithmeticLast4Ninth3At1031v : List Nat := [227, 435]
def arithmeticLast4Ninth3At1031a : List Nat := [82, 519, 84]
theorem arithmeticLast4Ninth3At1031 : gate 1031 arithmeticLast4Ninth3At1031f arithmeticLast4Ninth3At1031h arithmeticLast4Ninth3At1031u arithmeticLast4Ninth3At1031v arithmeticLast4Ninth3At1031a = true := by decide
def arithmeticLast4Ninth3At1129f : List Nat := [304, 579, 1]
def arithmeticLast4Ninth3At1129h : List Nat := [608, 458]
def arithmeticLast4Ninth3At1129u : List Nat := [291]
def arithmeticLast4Ninth3At1129v : List Nat := [432, 766]
def arithmeticLast4Ninth3At1129a : List Nat := [311, 737, 311]
theorem arithmeticLast4Ninth3At1129 : gate 1129 arithmeticLast4Ninth3At1129f arithmeticLast4Ninth3At1129h arithmeticLast4Ninth3At1129u arithmeticLast4Ninth3At1129v arithmeticLast4Ninth3At1129a = true := by decide
def arithmeticLast4Ninth5At1031f : List Nat := [0, 243, 443, 409, 876, 81, 1]
def arithmeticLast4Ninth5At1031h : List Nat := [374, 680, 492, 366, 606, 602]
def arithmeticLast4Ninth5At1031u : List Nat := [845, 666, 663, 79, 512]
def arithmeticLast4Ninth5At1031v : List Nat := [102, 597, 29, 888, 598, 6]
def arithmeticLast4Ninth5At1031a : List Nat := [37, 483, 973, 1440, 2374, 2291, 1838, 1077, 1314, 393, 4]
theorem arithmeticLast4Ninth5At1031 : gate 1031 arithmeticLast4Ninth5At1031f arithmeticLast4Ninth5At1031h arithmeticLast4Ninth5At1031u arithmeticLast4Ninth5At1031v arithmeticLast4Ninth5At1031a = true := by decide
def arithmeticLast4Ninth5At1129f : List Nat := [59, 611, 231, 536, 877, 1036, 1]
def arithmeticLast4Ninth5At1129h : List Nat := [745, 560, 1064, 1096, 508, 303]
def arithmeticLast4Ninth5At1129u : List Nat := [678, 606, 788, 925, 297]
def arithmeticLast4Ninth5At1129v : List Nat := [407, 413, 189, 993, 948, 625]
def arithmeticLast4Ninth5At1129a : List Nat := [304, 873, 1221, 2454, 3372, 4114, 4032, 3590, 2380, 809, 168]
theorem arithmeticLast4Ninth5At1129 : gate 1129 arithmeticLast4Ninth5At1129f arithmeticLast4Ninth5At1129h arithmeticLast4Ninth5At1129u arithmeticLast4Ninth5At1129v arithmeticLast4Ninth5At1129a = true := by decide
def arithmeticLast5Ninth2At1031f : List Nat := [877, 48, 1]
def arithmeticLast5Ninth2At1031h : List Nat := [73, 273]
def arithmeticLast5Ninth2At1031u : List Nat := [632]
def arithmeticLast5Ninth2At1031v : List Nat := [500, 398]
def arithmeticLast5Ninth2At1031a : List Nat := [573, 190, 106]
theorem arithmeticLast5Ninth2At1031 : gate 1031 arithmeticLast5Ninth2At1031f arithmeticLast5Ninth2At1031h arithmeticLast5Ninth2At1031u arithmeticLast5Ninth2At1031v arithmeticLast5Ninth2At1031a = true := by decide
def arithmeticLast5Ninth2At1129f : List Nat := [850, 8, 1]
def arithmeticLast5Ninth2At1129h : List Nat := [359, 372]
def arithmeticLast5Ninth2At1129u : List Nat := [819]
def arithmeticLast5Ninth2At1129v : List Nat := [756, 189]
def arithmeticLast5Ninth2At1129a : List Nat := [857, 315, 63]
theorem arithmeticLast5Ninth2At1129 : gate 1129 arithmeticLast5Ninth2At1129f arithmeticLast5Ninth2At1129h arithmeticLast5Ninth2At1129u arithmeticLast5Ninth2At1129v arithmeticLast5Ninth2At1129a = true := by decide
def arithmeticLast5Ninth3At1031f : List Nat := [465, 670, 1]
def arithmeticLast5Ninth3At1031h : List Nat := [332, 41]
def arithmeticLast5Ninth3At1031u : List Nat := [518]
def arithmeticLast5Ninth3At1031v : List Nat := [998, 440]
def arithmeticLast5Ninth3At1031a : List Nat := [555, 518, 18]
theorem arithmeticLast5Ninth3At1031 : gate 1031 arithmeticLast5Ninth3At1031f arithmeticLast5Ninth3At1031h arithmeticLast5Ninth3At1031u arithmeticLast5Ninth3At1031v arithmeticLast5Ninth3At1031a = true := by decide
def arithmeticLast5Ninth3At1129f : List Nat := [826, 1, 1]
def arithmeticLast5Ninth3At1129h : List Nat := [776, 539]
def arithmeticLast5Ninth3At1129u : List Nat := [1072]
def arithmeticLast5Ninth3At1129v : List Nat := [1034, 197]
def arithmeticLast5Ninth3At1129a : List Nat := [1495, 630, 95]
theorem arithmeticLast5Ninth3At1129 : gate 1129 arithmeticLast5Ninth3At1129f arithmeticLast5Ninth3At1129h arithmeticLast5Ninth3At1129u arithmeticLast5Ninth3At1129v arithmeticLast5Ninth3At1129a = true := by decide
def arithmeticLast5Ninth4At1031f : List Nat := [173, 339, 854, 1026, 452, 1013, 1]
def arithmeticLast5Ninth4At1031h : List Nat := [210, 879, 682, 505, 6, 343]
def arithmeticLast5Ninth4At1031u : List Nat := [273, 948, 873, 72, 267]
def arithmeticLast5Ninth4At1031v : List Nat := [649, 392, 693, 466, 112, 916]
def arithmeticLast5Ninth4At1031a : List Nat := [178, 882, 1589, 2619, 2929, 2848, 2825, 2050, 793, 305, 305]
theorem arithmeticLast5Ninth4At1031 : gate 1031 arithmeticLast5Ninth4At1031f arithmeticLast5Ninth4At1031h arithmeticLast5Ninth4At1031u arithmeticLast5Ninth4At1031v arithmeticLast5Ninth4At1031a = true := by decide
def arithmeticLast5Ninth4At1129f : List Nat := [917, 770, 547, 516, 1015, 468, 1]
def arithmeticLast5Ninth4At1129h : List Nat := [759, 530, 913, 615, 855, 393]
def arithmeticLast5Ninth4At1129u : List Nat := [710, 294, 961, 1018, 390]
def arithmeticLast5Ninth4At1129v : List Nat := [414, 230, 448, 351, 733, 654]
def arithmeticLast5Ninth4At1129a : List Nat := [855, 1072, 2069, 2807, 3708, 3387, 3151, 2842, 1807, 913, 228]
theorem arithmeticLast5Ninth4At1129 : gate 1129 arithmeticLast5Ninth4At1129f arithmeticLast5Ninth4At1129h arithmeticLast5Ninth4At1129u arithmeticLast5Ninth4At1129v arithmeticLast5Ninth4At1129a = true := by decide
def starLast2Ninth4At1031f : List Nat := [614, 539, 1]
def starLast2Ninth4At1031h : List Nat := [889, 273]
def starLast2Ninth4At1031u : List Nat := [942]
def starLast2Ninth4At1031v : List Nat := [363, 665]
def starLast2Ninth4At1031a : List Nat := [874, 1162, 177]
theorem starLast2Ninth4At1031 : gate 1031 starLast2Ninth4At1031f starLast2Ninth4At1031h starLast2Ninth4At1031u starLast2Ninth4At1031v starLast2Ninth4At1031a = true := by decide
def starLast2Ninth4At1129f : List Nat := [782, 684, 1]
def starLast2Ninth4At1129h : List Nat := [753, 542]
def starLast2Ninth4At1129u : List Nat := [866]
def starLast2Ninth4At1129v : List Nat := [567, 465]
def starLast2Ninth4At1129a : List Nat := [978, 1107, 224]
theorem starLast2Ninth4At1129 : gate 1129 starLast2Ninth4At1129f starLast2Ninth4At1129h starLast2Ninth4At1129u starLast2Ninth4At1129v starLast2Ninth4At1129a = true := by decide
def starLast2Ninth5At1031f : List Nat := [515, 226, 1]
def starLast2Ninth5At1031h : List Nat := [26, 305]
def starLast2Ninth5At1031u : List Nat := [843]
def starLast2Ninth5At1031v : List Nat := [274, 244]
def starLast2Ninth5At1031a : List Nat := [428, 272, 73]
theorem starLast2Ninth5At1031 : gate 1031 starLast2Ninth5At1031f starLast2Ninth5At1031h starLast2Ninth5At1031u starLast2Ninth5At1031v starLast2Ninth5At1031a = true := by decide
def starLast2Ninth5At1129f : List Nat := [767, 1013, 1]
def starLast2Ninth5At1129h : List Nat := [26, 402]
def starLast2Ninth5At1129u : List Nat := [984]
def starLast2Ninth5At1129v : List Nat := [630, 1076]
def starLast2Ninth5At1129a : List Nat := [683, 1132, 384]
theorem starLast2Ninth5At1129 : gate 1129 starLast2Ninth5At1129f starLast2Ninth5At1129h starLast2Ninth5At1129u starLast2Ninth5At1129v starLast2Ninth5At1129a = true := by decide
def starLast3Ninth4At1031f : List Nat := [952, 789, 1]
def starLast3Ninth4At1031h : List Nat := [984, 401]
def starLast3Ninth4At1031u : List Nat := [753]
def starLast3Ninth4At1031v : List Nat := [555, 880]
def starLast3Ninth4At1031a : List Nat := [1225, 1632, 343]
theorem starLast3Ninth4At1031 : gate 1031 starLast3Ninth4At1031f starLast3Ninth4At1031h starLast3Ninth4At1031u starLast3Ninth4At1031v starLast3Ninth4At1031a = true := by decide
def starLast3Ninth4At1129f : List Nat := [320, 878, 1]
def starLast3Ninth4At1129h : List Nat := [1084, 243]
def starLast3Ninth4At1129u : List Nat := [832]
def starLast3Ninth4At1129v : List Nat := [999, 503]
def starLast3Ninth4At1129a : List Nat := [1195, 1345, 109]
theorem starLast3Ninth4At1129 : gate 1129 starLast3Ninth4At1129f starLast3Ninth4At1129h starLast3Ninth4At1129u starLast3Ninth4At1129v starLast3Ninth4At1129a = true := by decide
def starLast3Ninth5At1031f : List Nat := [769, 577, 1]
def starLast3Ninth5At1031h : List Nat := [131, 495]
def starLast3Ninth5At1031u : List Nat := [151]
def starLast3Ninth5At1031v : List Nat := [727, 460]
def starLast3Ninth5At1031a : List Nat := [205, 492, 221]
theorem starLast3Ninth5At1031 : gate 1031 starLast3Ninth5At1031f starLast3Ninth5At1031h starLast3Ninth5At1031u starLast3Ninth5At1031v starLast3Ninth5At1031a = true := by decide
def starLast3Ninth5At1129f : List Nat := [127, 154, 1]
def starLast3Ninth5At1129h : List Nat := [372, 975]
def starLast3Ninth5At1129u : List Nat := [554]
def starLast3Ninth5At1129v : List Nat := [1125, 898]
def starLast3Ninth5At1129a : List Nat := [433, 1343, 776]
theorem starLast3Ninth5At1129 : gate 1129 starLast3Ninth5At1129f starLast3Ninth5At1129h starLast3Ninth5At1129u starLast3Ninth5At1129v starLast3Ninth5At1129a = true := by decide
def starLast4Ninth2At1031f : List Nat := [985, 339, 1]
def starLast4Ninth2At1031h : List Nat := [697, 370]
def starLast4Ninth2At1031u : List Nat := [801]
def starLast4Ninth2At1031v : List Nat := [541, 335]
def starLast4Ninth2At1031a : List Nat := [1131, 684, 121]
theorem starLast4Ninth2At1031 : gate 1031 starLast4Ninth2At1031f starLast4Ninth2At1031h starLast4Ninth2At1031u starLast4Ninth2At1031v starLast4Ninth2At1031a = true := by decide
def starLast4Ninth2At1129f : List Nat := [283, 878, 1]
def starLast4Ninth2At1129h : List Nat := [625, 951]
def starLast4Ninth2At1129u : List Nat := [1098]
def starLast4Ninth2At1129v : List Nat := [229, 1021]
def starLast4Ninth2At1129a : List Nat := [402, 1612, 861]
theorem starLast4Ninth2At1129 : gate 1129 starLast4Ninth2At1129f starLast4Ninth2At1129h starLast4Ninth2At1129u starLast4Ninth2At1129v starLast4Ninth2At1129a = true := by decide
def starLast4Ninth3At1031f : List Nat := [753, 492, 1]
def starLast4Ninth3At1031h : List Nat := [134, 732]
def starLast4Ninth3At1031u : List Nat := [683]
def starLast4Ninth3At1031v : List Nat := [486, 254]
def starLast4Ninth3At1031a : List Nat := [562, 704, 181]
theorem starLast4Ninth3At1031 : gate 1031 starLast4Ninth3At1031f starLast4Ninth3At1031h starLast4Ninth3At1031u starLast4Ninth3At1031v starLast4Ninth3At1031a = true := by decide
def starLast4Ninth3At1129f : List Nat := [130, 43, 1]
def starLast4Ninth3At1129h : List Nat := [233, 171]
def starLast4Ninth3At1129u : List Nat := [725]
def starLast4Ninth3At1129v : List Nat := [991, 108]
def starLast4Ninth3At1129a : List Nat := [288, 200, 17]
theorem starLast4Ninth3At1129 : gate 1129 starLast4Ninth3At1129f starLast4Ninth3At1129h starLast4Ninth3At1129u starLast4Ninth3At1129v starLast4Ninth3At1129a = true := by decide
def starLast4Ninth5At1031f : List Nat := [777, 940, 360, 203, 707, 453, 1]
def starLast4Ninth5At1031h : List Nat := [592, 66, 325, 415, 504, 770]
def starLast4Ninth5At1031u : List Nat := [59, 828, 372, 838, 854]
def starLast4Ninth5At1031v : List Nat := [142, 399, 658, 849, 737, 580]
def starLast4Ninth5At1031a : List Nat := [126, 916, 1504, 1984, 2656, 2952, 2313, 2293, 2182, 1210, 434]
theorem starLast4Ninth5At1031 : gate 1031 starLast4Ninth5At1031f starLast4Ninth5At1031h starLast4Ninth5At1031u starLast4Ninth5At1031v starLast4Ninth5At1031a = true := by decide
def starLast4Ninth5At1129f : List Nat := [1088, 532, 724, 818, 412, 336, 1]
def starLast4Ninth5At1129h : List Nat := [376, 1127, 448, 538, 219, 924]
def starLast4Ninth5At1129u : List Nat := [949, 511, 42, 491, 628]
def starLast4Ninth5At1129v : List Nat := [686, 257, 878, 764, 995, 708]
def starLast4Ninth5At1129a : List Nat := [1143, 1710, 1711, 3068, 3278, 3672, 2773, 2269, 1531, 1139, 580]
theorem starLast4Ninth5At1129 : gate 1129 starLast4Ninth5At1129f starLast4Ninth5At1129h starLast4Ninth5At1129u starLast4Ninth5At1129v starLast4Ninth5At1129a = true := by decide
def starLast5Ninth2At1031f : List Nat := [608, 209, 1]
def starLast5Ninth2At1031h : List Nat := [865, 264]
def starLast5Ninth2At1031u : List Nat := [526]
def starLast5Ninth2At1031v : List Nat := [467, 287]
def starLast5Ninth2At1031a : List Nat := [702, 467, 74]
theorem starLast5Ninth2At1031 : gate 1031 starLast5Ninth2At1031f starLast5Ninth2At1031h starLast5Ninth2At1031u starLast5Ninth2At1031v starLast5Ninth2At1031a = true := by decide
def starLast5Ninth2At1129f : List Nat := [668, 851, 1]
def starLast5Ninth2At1129h : List Nat := [86, 276]
def starLast5Ninth2At1129u : List Nat := [893]
def starLast5Ninth2At1129v : List Nat := [691, 459]
def starLast5Ninth2At1129a : List Nat := [581, 877, 113]
theorem starLast5Ninth2At1129 : gate 1129 starLast5Ninth2At1129f starLast5Ninth2At1129h starLast5Ninth2At1129u starLast5Ninth2At1129v starLast5Ninth2At1129a = true := by decide
def starLast5Ninth3At1031f : List Nat := [548, 463, 1]
def starLast5Ninth3At1031h : List Nat := [871, 466]
def starLast5Ninth3At1031u : List Nat := [955]
def starLast5Ninth3At1031v : List Nat := [1022, 540]
def starLast5Ninth3At1031a : List Nat := [1371, 1347, 245]
theorem starLast5Ninth3At1031 : gate 1031 starLast5Ninth3At1031f starLast5Ninth3At1031h starLast5Ninth3At1031u starLast5Ninth3At1031v starLast5Ninth3At1031a = true := by decide
def starLast5Ninth3At1129f : List Nat := [737, 92, 1]
def starLast5Ninth3At1129h : List Nat := [929, 573]
def starLast5Ninth3At1129u : List Nat := [112]
def starLast5Ninth3At1129v : List Nat := [599, 983]
def starLast5Ninth3At1129a : List Nat := [566, 1122, 499]
theorem starLast5Ninth3At1129 : gate 1129 starLast5Ninth3At1129f starLast5Ninth3At1129h starLast5Ninth3At1129u starLast5Ninth3At1129v starLast5Ninth3At1129a = true := by decide
def starLast5Ninth4At1031f : List Nat := [83, 718, 137, 213, 484, 935, 1]
def starLast5Ninth4At1031h : List Nat := [197, 1010, 1, 614, 876, 187]
def starLast5Ninth4At1031u : List Nat := [896, 244, 921, 350, 730]
def starLast5Ninth4At1031v : List Nat := [575, 775, 639, 98, 28, 575]
def starLast5Ninth4At1031a : List Nat := [182, 1355, 1245, 1875, 1948, 2953, 2129, 1367, 1045, 1156, 105]
theorem starLast5Ninth4At1031 : gate 1031 starLast5Ninth4At1031f starLast5Ninth4At1031h starLast5Ninth4At1031u starLast5Ninth4At1031v starLast5Ninth4At1031a = true := by decide
def starLast5Ninth4At1129f : List Nat := [751, 607, 966, 142, 988, 275, 1]
def starLast5Ninth4At1129h : List Nat := [639, 820, 506, 715, 1083, 385]
def starLast5Ninth4At1129u : List Nat := [50, 608, 686, 752, 1021]
def starLast5Ninth4At1129v : List Nat := [1019, 183, 741, 544, 360, 273]
def starLast5Ninth4At1129a : List Nat := [610, 1275, 1835, 2969, 3815, 3475, 3194, 2079, 1781, 634, 94]
theorem starLast5Ninth4At1129 : gate 1129 starLast5Ninth4At1129f starLast5Ninth4At1129h starLast5Ninth4At1129u starLast5Ninth4At1129v starLast5Ninth4At1129a = true := by decide
end RKCert.Portable.SDIRK8SixOrdinaryBothTailPegsAtSilentEighth
end
