module
public import Init

@[expose] public section

namespace ERK12.FiveHeadPairedRaw

def roots : List Int := [52,81,91,101,130]

def jacobi (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x*x+20*x-1

def prim (a b x : Int) (k : Nat) : Int :=
  ((60 / Int.ofNat (k+3))*x^(k+3) -
     (60 / Int.ofNat (k+2))*(a+b)*x^(k+2) +
     (60 / Int.ofNat (k+1))*a*b*x^(k+1)) % 181

def determinant (a b x y : Int) : Int :=
  (prim a b x 1 * (prim a b y 2 * x^3 - prim a b y 3 * x^2)
    - prim a b x 2 * (prim a b y 1 * x^3 - prim a b y 3 * x)
    + prim a b x 3 * (prim a b y 1 * x^2 - prim a b y 2 * x)) % 181

def tests : List Int :=
  (0 :: roots).flatMap (fun a => ((0 :: roots).filter (· > a)).flatMap
    (fun b => let xs := roots.filter (fun x => x != a && x != b)
      xs.flatMap (fun x => (xs.filter (· != x)).map
        (fun y => determinant a b x y))))

theorem exactRoots :
    roots.Nodup ∧ roots.all (fun x => x != 0 && x != 1 &&
      jacobi x % 181 == 0) = true := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem allTests :
    tests.length = 120 ∧ tests.all (· != 0) = true ∧
      tests.foldl (fun a z => a*z % 181) 1 = 76 := by
  decide

end ERK12.FiveHeadPairedRaw
