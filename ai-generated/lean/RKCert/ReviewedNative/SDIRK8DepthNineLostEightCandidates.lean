module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineLostEightCandidates

def plus : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y) :: plus xs ys

def prodP : List Int → List Int → List Int
  | [], _ => []
  | x::xs, ys => plus (ys.map (x * ·)) (0 :: prodP xs ys)

def power (f : List Int) : Nat → List Int
  | 0 => [1]
  | k+1 => prodP f (power f k)

def atRat (f : List Int) (k : Int) (m : Nat) : Int :=
  ((f.zipIdx).map (fun w => w.1 * k ^ w.2 * (1000 : Int) ^ (m-w.2))).sum

def f0 : List Int := [0, 1]
def f1 : List Int := [-1, 4]
def f2 : List Int := [-1, 6]
def f3 : List Int := [-1, 12]
def f4 : List Int := [-1, 0, 0, 210]
def f5 : List Int := [1, -8, 8]
def f6 : List Int := [1, -12, 24]
def c0 : Bool := (prodP (prodP (prodP [1] (power f1 3)) (power f2 4)) (power f3 3)) == [1, -72, 2280, -41824, 492432, -3891456, 20922624, -75644928, 176173056, -238878720, 143327232]
def c1 : Bool := (prodP [1] (power f2 4)) == [1, -24, 216, -864, 1296]
def c2 : Bool := (prodP (prodP [1] (power f2 3)) (power f5 1)) == [-1, 26, -260, 1224, -2592, 1728]
def c3 : Bool := (prodP (prodP (prodP [1] (power f2 2)) (power f4 1)) (power f6 1)) == [-1, 24, -204, 930, -5904, 42840, -151200, 181440]
def c4 : Bool := (prodP [1] (power f2 2)) == [1, -12, 36]
def c5 : Bool := (prodP (prodP (prodP [1] (power f1 2)) (power f2 3)) (power f3 2)) == [-1, 50, -1036, 11544, -74880, 283392, -580608, 497664]
def c6 : Bool := (prodP (prodP (prodP [1] (power f1 4)) (power f2 4)) (power f3 4)) == [1, -88, 3480, -81760, 1271056, -13777920, 106822656, -597196800, 2390777856, -6688604160, 12421693440, -13759414272, 6879707136]
def c7 : Bool := (prodP (prodP (prodP (prodP (prodP (prodP [1] (power f1 3)) (power f2 8)) (power f3 3)) (power f4 4)) (power f5 1)) (power f6 2)) == [1, -128, 7688, -288904, 7658144, -153601856, 2453831064, -32622230784, 375328683456, -3856400981280, 36086848411392, -310341488949504, 2464917486864912, -18186363616287744, 125363598973610112, -809473878693024768, 4893827922016823808, -27692651293995626496, 146791502008948334592, -728324439431817609216, 3367562878104144777216, -14422326790709533409280, 56927040099659807293440, -205849669099091003965440, 672719795150201074483200, -1937356796683667216793600, 4749533675716222491033600, -9530567234755177218048000, 15001175195364259528704000, -17610737301260341346304000, 14369180527851019960320000, -7213490466113464565760000, 1664651646026184130560000]
def c8 : Bool := (prodP (prodP [1] (power f2 5)) (power f4 2)) == [-1, 30, -360, 2580, -19080, 158976, -951300, 4044600, -19141920, 95256000, -285768000, 342921600]
def c9 : Bool := (prodP (prodP [1] (power f2 4)) (power f4 2)) == [1, -24, 216, -1284, 11376, -90720, 406980, -1602720, 9525600, -38102400, 57153600]
def c10 : Bool := decide (atRat f1 249 1 * atRat f1 251 1 < 0)
def c11 : Bool := decide (atRat f2 166 1 * atRat f2 167 1 < 0)
def c12 : Bool := decide (atRat f3 83 1 * atRat f3 84 1 < 0)
def c13 : Bool := decide (atRat f4 168 3 * atRat f4 169 3 < 0)
def c14 : Bool := decide (atRat f5 146 2 * atRat f5 147 2 < 0)
def c15 : Bool := decide (atRat f5 853 2 * atRat f5 854 2 < 0)
def c16 : Bool := decide (atRat f6 105 2 * atRat f6 106 2 < 0)
def c17 : Bool := decide (atRat f6 394 2 * atRat f6 395 2 < 0)

theorem allMaskFactorsAndRealBrackets : (c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9 && c10 && c11 && c12 && c13 && c14 && c15 && c16 && c17) = true := by decide

end RKCert.Portable.SDIRK8DepthNineLostEightCandidates

#print axioms RKCert.Portable.SDIRK8DepthNineLostEightCandidates.allMaskFactorsAndRealBrackets
