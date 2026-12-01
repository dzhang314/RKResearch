module
public import Init

@[expose] public section

namespace ERK12.FiveHeadProperQuadratic

abbrev R := List Nat

def get (a : R) (i : Nat) : Nat := a[i]?.getD 0
def one : R := [1,0,0,0]
def zero : R := [0,0,0,0]

def add (a b : R) : R :=
  (List.range 4).map (fun i => (get a i+get b i)%43)

def raw (a b : R) (k : Nat) : Nat :=
  ((List.range 4).foldl
    (fun n i => n + if i ≤ k then get a i * get b (k-i) else 0) 0) % 43

def step (m a : R) (i : Nat) : R :=
  (List.range 7).map (fun j =>
    if i ≤ j ∧ j < i+4 then
      (get a j + 43 - (get a (i+4) * get m (j-i))%43)%43
    else if j = i+4 then 0 else get a j)

def mul (m a b : R) : R :=
  (([2,1,0] : List Nat).foldl (step m)
    ((List.range 7).map (raw a b))).take 4

def pget (a : List R) (i : Nat) : R := a[i]?.getD zero

def coeff (m : R) (a b : List R) (k : Nat) : R :=
  (List.range a.length).foldl (fun s i =>
    if i ≤ k then add s (mul m (pget a i) (pget b (k-i))) else s) zero

def checks (m : R) (f g u v : List R) (fInv gInv : R) : Bool :=
  f.length == 6 && g.length == 11 && u.length == 10 && v.length == 5 &&
  mul m (pget f 5) fInv == one && mul m (pget g 10) gInv == one &&
  (List.range 15).all (fun k => add (coeff m f u k) (coeff m g v k) ==
    if k == 0 then one else zero)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem primeCheck : (List.range 5).all (fun n => 43%(n+2) != 0) = true :=
  by decide

theorem places :
    (2*22-1 : Nat)%43 = 0 ∧
    (66*42^4+84*42^2+1 : Nat)%43 = (132*42^3+18*42 : Nat)%43 :=
  by decide

def r22Mod : R := [24, 35, 5, 1]

def r22Sing : R := [13, 22, 14, 28]

def r22SingInv : R := [4, 23, 1, 31]

def r22F : List R := [[36, 32, 29, 28], [42, 3, 3, 27], [25, 11, 25, 24], [33, 25, 3, 25], [35, 25, 32, 39], [28, 10, 10, 22]]

def r22G : List R := [[42, 30, 16, 41], [17, 3, 26, 17], [41, 36, 0, 26], [36, 40, 25, 6], [5, 38, 1, 26], [42, 24, 0, 42], [36, 30, 14, 5], [28, 39, 23, 28], [37, 8, 14, 22], [21, 39, 26, 23], [35, 32, 18, 7]]

def r22U : List R := [[5, 31, 4, 31], [30, 37, 0, 20], [18, 25, 22, 35], [33, 4, 24, 38], [20, 26, 21, 14], [18, 39, 31, 9], [19, 28, 2, 15], [11, 29, 1, 18], [42, 11, 10, 18], [8, 0, 35, 5]]

def r22V : List R := [[34, 31, 30, 3], [42, 4, 8, 6], [5, 40, 16, 22], [18, 0, 4, 10], [1, 10, 32, 8]]

def r22FInv : R := [17, 10, 35, 20]

def r22GInv : R := [37, 9, 26, 7]

theorem r22Bezout : checks r22Mod r22F r22G r22U r22V r22FInv r22GInv = true := by decide
theorem r22SingularUnit : mul r22Mod r22Sing r22SingInv = one := by decide

def r42Mod : R := [31, 19, 15, 34]

def r42Sing : R := [15, 23, 42, 6]

def r42SingInv : R := [35, 20, 12, 2]

def r42F : List R := [[35, 39, 23, 30], [5, 21, 8, 2], [28, 16, 21, 25], [37, 33, 32, 25], [33, 22, 16, 5], [18, 3, 26, 13]]

def r42G : List R := [[33, 39, 39, 2], [20, 20, 31, 18], [38, 27, 5, 37], [33, 12, 19, 12], [5, 21, 5, 35], [2, 41, 24, 11], [0, 27, 42, 3], [2, 9, 8, 25], [31, 7, 17, 41], [36, 40, 41, 38], [5, 1, 39, 7]]

def r42U : List R := [[0, 22, 4, 34], [31, 37, 39, 9], [0, 9, 35, 42], [18, 6, 24, 3], [23, 5, 15, 15], [40, 15, 30, 22], [26, 35, 41, 17], [18, 19, 37, 7], [34, 31, 25, 19], [4, 36, 30, 18]]

def r42V : List R := [[15, 9, 28, 7], [31, 1, 42, 14], [25, 4, 34, 10], [0, 23, 23, 20], [26, 7, 33, 0]]

def r42FInv : R := [13, 15, 9, 0]

def r42GInv : R := [23, 12, 12, 2]

theorem r42Bezout : checks r42Mod r42F r42G r42U r42V r42FInv r42GInv = true := by decide
theorem r42SingularUnit : mul r42Mod r42Sing r42SingInv = one := by decide

end ERK12.FiveHeadProperQuadratic
