module

public import Init

@[expose] public section

namespace ERK12.FiveHeadUncoupledNonfixedRank17

def xi : List Int := [52,81,91,101,130]
def jacobi (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x^2+20*x-1

def jf42 (x : Int) : Int :=
  x*x*(792*x^5-2310*x^4+2520*x^3-1260*x*x+280*x-21)

def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map (fun j =>
    ((List.range (j+1)).map (fun i => coeff a i * coeff b (j-i))).sum)

def jxg60 (x y : Int) : Int :=
  let g := (xi.filter (· != x)).foldl (fun q z => mul q [-z,1]) [1]
  ((List.range g.length).map (fun i =>
    coeff g i * (60 / Int.ofNat (i+2)) * y^(i+2))).sum

def gate (x y : Int) : Int :=
  (jf42 x * jxg60 x y - jf42 y * jxg60 x x) % 181

def gates : List Int :=
  xi.flatMap (fun x => (xi.filter (· != x)).map (gate x))

theorem split :
    (List.range 12).all (fun n => 181%(n+2) != 0) = true ∧
    (0 :: 1 :: xi).Nodup ∧ (132 : Int) % 181 ≠ 0 ∧
    (42 : Int) % 181 ≠ 0 ∧ (60 : Int) % 181 ≠ 0 ∧
    xi.all (fun x => jacobi x % 181 == 0) = true := by decide

theorem nonzero :
    gates.length = 20 ∧ gates.all (· != 0) = true ∧
    gates.foldl (fun a b => (a*b)%181) 1 = 45 := by decide

end ERK12.FiveHeadUncoupledNonfixedRank17
