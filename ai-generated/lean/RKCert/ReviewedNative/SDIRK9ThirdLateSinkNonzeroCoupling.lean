module

public import Init

/-! Coefficient-level Bezout receipts for the fourth and fifth sink-match couplings. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdLateSinkNonzeroCoupling
def val (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a z => (a+x*z)%p) 0
def check (f g a b : List Nat) (p lo n : Nat) : Bool :=
  (List.range n).all fun j => ((val f (lo+j) p)*(val a (lo+j) p)+(val g (lo+j) p)*(val b (lo+j) p))%p == 1
def f233p0 : List Nat := [14, 70, 46, 118, 78, 119, 62, 81, 61, 122]
def g233p0 : List Nat := [139, 139, 46, 40, 24, 158, 49, 40, 137, 214, 194, 18, 158, 101, 78, 74, 211, 219, 135]
def a233p0 : List Nat := [16, 66, 27, 53, 104, 188, 68, 125, 27, 41, 59, 164, 162, 179, 169, 229, 179, 172]
def b233p0 : List Nat := [104, 121, 95, 188, 81, 81, 70, 211, 100]
theorem c233p0d0 : check f233p0 g233p0 a233p0 b233p0 233 0 8 = true := by decide
theorem c233p0d8 : check f233p0 g233p0 a233p0 b233p0 233 8 8 = true := by decide
theorem c233p0d16 : check f233p0 g233p0 a233p0 b233p0 233 16 8 = true := by decide
theorem c233p0d24 : check f233p0 g233p0 a233p0 b233p0 233 24 3 = true := by decide
def f233p1 : List Nat := [127, 72, 220, 177, 137, 93]
def g233p1 : List Nat := [178, 82, 229, 124, 156, 183, 151, 173, 3, 95, 18, 130]
def a233p1 : List Nat := [126, 36, 206, 203, 56, 209, 120, 78, 18, 147, 4]
def b233p1 : List Nat := [113, 120, 185, 183, 76]
theorem c233p1d0 : check f233p1 g233p1 a233p1 b233p1 233 0 8 = true := by decide
theorem c233p1d8 : check f233p1 g233p1 a233p1 b233p1 233 8 8 = true := by decide
def f233p2 : List Nat := [44, 136, 149, 27, 66, 151, 217, 222, 141, 6]
def g233p2 : List Nat := [115, 176, 9, 12, 64, 124, 131, 193, 12, 13, 8]
def a233p2 : List Nat := [154, 25, 224, 102, 54, 205, 75, 72, 115, 189]
def b233p2 : List Nat := [12, 27, 36, 108, 24, 40, 71, 24, 33]
theorem c233p2d0 : check f233p2 g233p2 a233p2 b233p2 233 0 8 = true := by decide
theorem c233p2d8 : check f233p2 g233p2 a233p2 b233p2 233 8 8 = true := by decide
theorem c233p2d16 : check f233p2 g233p2 a233p2 b233p2 233 16 3 = true := by decide
def f233p3 : List Nat := [148, 98, 199, 108, 96, 20]
def g233p3 : List Nat := [161, 93, 166, 140, 84, 41, 188]
def a233p3 : List Nat := [163, 232, 103, 1, 144, 228]
def b233p3 : List Nat := [170, 64, 142, 175, 179]
theorem c233p3d0 : check f233p3 g233p3 a233p3 b233p3 233 0 8 = true := by decide
theorem c233p3d8 : check f233p3 g233p3 a233p3 b233p3 233 8 3 = true := by decide
def f65537p0 : List Nat := [37134, 15045, 53903, 46186, 12337, 25915, 59381, 25124, 26516, 14943]
def g65537p0 : List Nat := [14748, 28447, 23264, 27398, 39446, 58781, 2470, 55224, 60261, 5706, 37793, 20127, 27283, 60504, 47327, 52427, 38368, 25233, 10931]
def a65537p0 : List Nat := [19610, 33156, 56685, 45217, 29214, 62592, 36262, 3516, 6827, 56309, 25587, 21298, 23197, 6320, 59807, 62759, 32403, 22187]
def b65537p0 : List Nat := [50587, 13353, 61374, 11783, 21788, 7580, 28279, 10268, 42851]
theorem c65537p0d0 : check f65537p0 g65537p0 a65537p0 b65537p0 65537 0 8 = true := by decide
theorem c65537p0d8 : check f65537p0 g65537p0 a65537p0 b65537p0 65537 8 8 = true := by decide
theorem c65537p0d16 : check f65537p0 g65537p0 a65537p0 b65537p0 65537 16 8 = true := by decide
theorem c65537p0d24 : check f65537p0 g65537p0 a65537p0 b65537p0 65537 24 3 = true := by decide
def f65537p1 : List Nat := [52960, 36929, 42584, 4103, 8436, 31273]
def g65537p1 : List Nat := [23294, 11340, 39277, 29518, 60551, 1021, 9383, 34280, 25337, 12574, 47317, 43575]
def a65537p1 : List Nat := [54970, 8484, 52198, 24329, 8897, 18160, 49549, 29894, 29239, 25762, 43442]
def b65537p1 : List Nat := [17849, 58343, 4618, 48218, 59353]
theorem c65537p1d0 : check f65537p1 g65537p1 a65537p1 b65537p1 65537 0 8 = true := by decide
theorem c65537p1d8 : check f65537p1 g65537p1 a65537p1 b65537p1 65537 8 8 = true := by decide
def f65537p2 : List Nat := [488, 57686, 25358, 26103, 26135, 49349, 60884, 10184, 18799, 36175]
def g65537p2 : List Nat := [26280, 53212, 52554, 3732, 13609, 49962, 14927, 55249, 20455, 96, 21399]
def a65537p2 : List Nat := [40976, 877, 25022, 4108, 35381, 3599, 38252, 41530, 1344, 45795]
def b65537p2 : List Nat := [30040, 41775, 51565, 26503, 25239, 26308, 42011, 35788, 3841]
theorem c65537p2d0 : check f65537p2 g65537p2 a65537p2 b65537p2 65537 0 8 = true := by decide
theorem c65537p2d8 : check f65537p2 g65537p2 a65537p2 b65537p2 65537 8 8 = true := by decide
theorem c65537p2d16 : check f65537p2 g65537p2 a65537p2 b65537p2 65537 16 3 = true := by decide
def f65537p3 : List Nat := [36157, 8761, 36939, 25451, 34857, 9427]
def g65537p3 : List Nat := [34277, 45309, 10906, 46671, 43386, 36584, 56003]
def a65537p3 : List Nat := [41934, 60479, 40324, 10736, 42532, 46283]
def b65537p3 : List Nat := [10638, 38240, 19627, 47337, 15236]
theorem c65537p3d0 : check f65537p3 g65537p3 a65537p3 b65537p3 65537 0 8 = true := by decide
theorem c65537p3d8 : check f65537p3 g65537p3 a65537p3 b65537p3 65537 8 3 = true := by decide
end RKCert.Portable.SDIRK9ThirdLateSinkNonzeroCoupling
end
