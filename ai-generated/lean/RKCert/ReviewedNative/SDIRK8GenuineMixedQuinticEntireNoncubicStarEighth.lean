module

public import Init

/-! Source-bound finite-place unit receipts for the entire genuine noncubic-star quintic eighth sector. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticEntireNoncubicStarEighth

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (1<f.length ∧ f.length≤20 ∧ h.length<f.length ∧ u.length<f.length ∧ v.length<f.length ∧ a.length≤40) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (40*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
def place977Suffix0f : List Nat := [298, 177, 96, 194, 658, 786, 736, 730, 950, 127, 377, 423, 459, 772, 538, 939, 1]
def place977Suffix0h : List Nat := [606, 306, 184, 429, 804, 704, 816, 159, 247, 691, 81, 442, 562, 191, 919, 722]
def place977Suffix0u : List Nat := [532, 827, 845, 890, 723, 588, 488, 265, 314, 276, 799, 44, 490, 704, 797]
def place977Suffix0v : List Nat := [875, 144, 418, 755, 642, 604, 104, 518, 396, 257, 757, 699, 414, 78, 604, 574]
def place977Suffix0a : List Nat := [705, 712, 929, 1622, 2484, 3201, 4023, 4605, 5642, 6157, 5835, 6224, 6190, 6354, 8128, 8324, 8089, 7800, 7747, 6770, 5810, 4780, 3989, 3544, 3351, 3519, 2772, 2316, 1854, 1753, 425]
theorem place977Suffix0Empty : gate 977 place977Suffix0f place977Suffix0h place977Suffix0u place977Suffix0v place977Suffix0a = true := by decide
def place977Suffix1f : List Nat := [298, 177, 96, 194, 658, 786, 736, 730, 950, 127, 377, 423, 459, 772, 538, 939, 1]
def place977Suffix1h : List Nat := [207, 874, 640, 147, 852, 812, 670, 771, 331, 942, 782, 233, 806, 885, 393, 102]
def place977Suffix1u : List Nat := [356, 806, 283, 175, 863, 5, 664, 153, 136, 398, 253, 445, 283, 357, 578]
def place977Suffix1v : List Nat := [35, 535, 232, 185, 519, 7, 839, 319, 559, 73, 223, 218, 58, 148, 885, 320]
def place977Suffix1a : List Nat := [116, 455, 818, 857, 1261, 2178, 2653, 3207, 4173, 3977, 4331, 4696, 4871, 5058, 5807, 6263, 6295, 5351, 5349, 5775, 4365, 4148, 2868, 2658, 2779, 1883, 2124, 2057, 1323, 777, 34]
theorem place977Suffix1Empty : gate 977 place977Suffix1f place977Suffix1h place977Suffix1u place977Suffix1v place977Suffix1a = true := by decide
def place977Suffix2f : List Nat := [298, 177, 96, 194, 658, 786, 736, 730, 950, 127, 377, 423, 459, 772, 538, 939, 1]
def place977Suffix2h : List Nat := [657, 619, 165, 184, 428, 578, 743, 283, 695, 841, 944, 503, 467, 467, 590, 20]
def place977Suffix2u : List Nat := [56, 35, 205, 238, 748, 188, 912, 653, 24, 229, 194, 431, 503, 337, 39]
def place977Suffix2v : List Nat := [446, 47, 206, 332, 670, 682, 850, 6, 269, 726, 925, 381, 563, 759, 530, 340]
def place977Suffix2a : List Nat := [317, 335, 318, 570, 1236, 1588, 2278, 2141, 2617, 3666, 5093, 5286, 5621, 5701, 6932, 6451, 6108, 6412, 6700, 6999, 5690, 4813, 4197, 3648, 3285, 2479, 2115, 1586, 844, 254, 7]
theorem place977Suffix2Empty : gate 977 place977Suffix2f place977Suffix2h place977Suffix2u place977Suffix2v place977Suffix2a = true := by decide
def place2711Suffix0f : List Nat := [2201, 2400, 2694, 2578, 215, 225, 1877, 1865, 2413, 2527, 1156, 2227, 2412, 1743, 1]
def place2711Suffix0h : List Nat := [804, 2503, 1468, 301, 2332, 1782, 2461, 2293, 2474, 1645, 752, 2372, 540, 2187]
def place2711Suffix0u : List Nat := [2198, 602, 2159, 900, 86, 2236, 1937, 850, 1721, 766, 757, 588, 2433]
def place2711Suffix0v : List Nat := [993, 1199, 908, 1938, 2043, 2648, 2103, 2159, 1498, 199, 864, 1505, 512, 1624]
def place2711Suffix0a : List Nat := [2079, 3707, 6384, 7503, 7633, 10575, 13097, 15323, 19794, 20399, 18615, 22667, 24776, 24547, 24710, 21046, 17046, 16950, 16644, 13943, 10952, 9143, 5464, 4904, 5280, 2301, 1311]
theorem place2711Suffix0Empty : gate 2711 place2711Suffix0f place2711Suffix0h place2711Suffix0u place2711Suffix0v place2711Suffix0a = true := by decide
def place2711Suffix1f : List Nat := [2201, 2400, 2694, 2578, 215, 225, 1877, 1865, 2413, 2527, 1156, 2227, 2412, 1743, 1]
def place2711Suffix1h : List Nat := [869, 114, 2324, 1645, 2449, 583, 571, 2344, 177, 975, 104, 278, 1078, 2288]
def place2711Suffix1u : List Nat := [2317, 2240, 104, 165, 2663, 813, 1754, 686, 1965, 1480, 475, 1661, 589]
def place2711Suffix1v : List Nat := [1026, 387, 241, 1676, 1073, 2350, 1329, 1892, 2384, 1131, 980, 391, 2710, 1719]
def place2711Suffix1a : List Nat := [2210, 4037, 5343, 6157, 6508, 6602, 9724, 14479, 13810, 16116, 16762, 17122, 20698, 17755, 16748, 15755, 15540, 14889, 11385, 11555, 10183, 7892, 5097, 3594, 3176, 3350, 1451]
theorem place2711Suffix1Empty : gate 2711 place2711Suffix1f place2711Suffix1h place2711Suffix1u place2711Suffix1v place2711Suffix1a = true := by decide
def place2711Suffix2f : List Nat := [2201, 2400, 2694, 2578, 215, 225, 1877, 1865, 2413, 2527, 1156, 2227, 2412, 1743, 1]
def place2711Suffix2h : List Nat := [508, 2098, 1916, 2007, 1585, 104, 2522, 2547, 266, 2492, 1613, 50, 1754, 1231]
def place2711Suffix2u : List Nat := [1375, 2610, 2253, 2471, 1566, 2701, 579, 2700, 1283, 875, 2166, 1491, 357]
def place2711Suffix2v : List Nat := [1247, 2576, 1345, 1673, 2411, 474, 1131, 39, 719, 72, 197, 2155, 1580, 1636]
def place2711Suffix2a : List Nat := [1350, 4784, 8633, 12000, 13622, 14185, 13681, 17614, 18067, 18313, 22820, 21837, 22709, 26158, 23030, 18554, 16937, 14885, 14052, 11788, 10502, 7624, 6511, 5499, 3308, 2006, 743]
theorem place2711Suffix2Empty : gate 2711 place2711Suffix2f place2711Suffix2h place2711Suffix2u place2711Suffix2v place2711Suffix2a = true := by decide
def place5023Suffix0f : List Nat := [1627, 4510, 208, 24, 1]
def place5023Suffix0h : List Nat := [1376, 2666, 3202, 2175]
def place5023Suffix0u : List Nat := [1280, 1507, 2372]
def place5023Suffix0v : List Nat := [476, 1011, 2561, 4015]
def place5023Suffix0a : List Nat := [545, 2167, 3716, 5508, 4307, 3680, 1739]
theorem place5023Suffix0Empty : gate 5023 place5023Suffix0f place5023Suffix0h place5023Suffix0u place5023Suffix0v place5023Suffix0a = true := by decide
def place5023Suffix1f : List Nat := [1627, 4510, 208, 24, 1]
def place5023Suffix1h : List Nat := [3823, 147, 3017, 4806]
def place5023Suffix1u : List Nat := [4786, 3110, 2827]
def place5023Suffix1v : List Nat := [1353, 909, 2003, 3462]
def place5023Suffix1a : List Nat := [2580, 6036, 6270, 7224, 2307, 4010, 3313]
theorem place5023Suffix1Empty : gate 5023 place5023Suffix1f place5023Suffix1h place5023Suffix1u place5023Suffix1v place5023Suffix1a = true := by decide
def place5023Suffix2f : List Nat := [1627, 4510, 208, 24, 1]
def place5023Suffix2h : List Nat := [4510, 3600, 106, 4487]
def place5023Suffix2u : List Nat := [1057, 3685, 3981]
def place5023Suffix2v : List Nat := [973, 3525, 243, 3278]
def place5023Suffix2a : List Nat := [1216, 6005, 7407, 7793, 5686, 306, 2929]
theorem place5023Suffix2Empty : gate 5023 place5023Suffix2f place5023Suffix2h place5023Suffix2u place5023Suffix2v place5023Suffix2a = true := by decide
end RKCert.Portable.SDIRK8GenuineMixedQuinticEntireNoncubicStarEighth
end
