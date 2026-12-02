module

public import Init

/-! All six final univariate fibre Bezout certificates on all original split components.
    The product degree bound and original tableau transport are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ZeroBetaFourthClosure
def hor (cs : List Nat) (h p : Nat) : Nat := cs.foldr (fun c v => (c+h*v)%p) 0
def checks (p : Nat) (a b u v : List Nat) : Bool :=
  (List.range 8).all fun t => (hor a t p*hor u t p+hor b t p*hor v t p)%p == 1
theorem fibre1663_0 : checks 1663 [1258, 693, 1480, 961, 1208] [32, 332, 1523, 1228, 255] [574, 1259, 1324, 1323] [145, 596, 685, 502] = true := by decide
theorem fibre1663_1 : checks 1663 [1481, 150, 1477, 1514, 122] [677, 705, 996, 1633, 1582] [1315, 565, 106, 725] [1341, 1343, 1413, 1441] = true := by decide
theorem fibre1663_2 : checks 1663 [695, 752, 52, 832, 551] [993, 774, 202, 1265, 1143] [678, 1064, 502, 1212] [398, 448, 757, 376] = true := by decide
theorem fibre4073_0 : checks 4073 [3586, 2172, 1353, 3275, 1194] [871, 1577, 1522, 3420, 1621] [1047, 456, 1480, 2317] [2830, 3673, 3116, 1703] = true := by decide
theorem fibre4073_1 : checks 4073 [3477, 3333, 3320, 2635, 4020] [247, 2095, 3645, 2614, 416] [3812, 2171, 2708, 1192] [3806, 3819, 1765, 2580] = true := by decide
theorem fibre4073_2 : checks 4073 [2858, 3745, 248, 3786, 4044] [3925, 3568, 3971, 3591, 1854] [2163, 1148, 2742, 3276] [1342, 3274, 929, 3452] = true := by decide
end RKCert.Portable.SDIRK9ZeroBetaFourthClosure
end
