module

public import Init

@[expose] public section

namespace ERK12.FiveHeadFourAdjointCoupledCubic

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def xi : List Int := [52,81,91,101,130]
def sites : List Int := 0 :: xi

def jacobi (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x^2+20*x-1

def jacobiDerivative (x : Int) : Int :=
  660*x^4-1320*x^3+900*x^2-240*x+20

theorem primeCheck : (List.range 12).all (fun n => 181%(n+2) != 0) = true := by decide

theorem split :
    (0 :: 1 :: xi).Nodup ∧ (132 : Int) % 181 ≠ 0 ∧ (60 : Int) % 181 ≠ 0 ∧
    xi.all (fun x => jacobi x % 181 == 0 && jacobiDerivative x % 181 != 0) = true :=
  by decide

def subsets : Nat → List Int → List (List Int)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, r::s => (subsets k s).map (fun z => r::z) ++ subsets (k+1) s

def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map (fun j =>
    ((List.range (j+1)).map (fun i => coeff a i * coeff b (j-i))).sum)

def gate (rs : List Int) (a : Int) : Int :=
  let c := rs.foldl (fun b r => mul b [1-r,-1]) [1]
  let y := 1-a
  ((List.range c.length).map (fun j =>
    coeff c j * (60 / Int.ofNat (j+2)) * y^(j+2))).sum % 181

def gates (k : Nat) : List Int :=
  (subsets k sites).flatMap (fun rs =>
    (sites.filter (fun a => rs.all (· != a))).map (gate rs))

theorem quadratic :
    (gates 2).length = 60 ∧ (gates 2).all (· != 0) = true ∧
    (gates 2).foldl (fun a b => (a*b)%181) 1 = 130 := by decide

theorem cubic :
    (gates 3).length = 60 ∧ (gates 3).all (· != 0) = true ∧
    (gates 3).foldl (fun a b => (a*b)%181) 1 = 12 := by decide

end ERK12.FiveHeadFourAdjointCoupledCubic
