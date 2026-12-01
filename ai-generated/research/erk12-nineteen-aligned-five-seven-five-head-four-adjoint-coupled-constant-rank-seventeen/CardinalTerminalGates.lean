module

public import Init

@[expose] public section

namespace ERK12.FiveHeadConstantSeventeenTail

def xi : List Int := [52,81,91,101,130]

def jacobi (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x^2+20*x-1

def jf42 (x : Int) : Int :=
  x*x*(792*x^5-2310*x^4+2520*x^3-1260*x*x+280*x-21)

def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map (fun j =>
    ((List.range (j+1)).map (fun i => coeff a i * coeff b (j-i))).sum)

def eval (a : List Int) (x : Int) : Int :=
  ((List.range a.length).map (fun i => coeff a i * x^i)).sum

def cardinalNumerator (x : Int) : List Int :=
  (xi.filter (· != x)).foldl (fun p a => mul p [-a,1]) [0,-1,1]

def j420 (p : List Int) (x : Int) : Int :=
  ((List.range p.length).map (fun i =>
    coeff p i * (420 / Int.ofNat (i+1)) * x^(i+1))).sum

def gate (x : Int) : Int :=
  let p := cardinalNumerator x
  (j420 p 1 * jf42 x * (1-42*(1-x)) - j420 p x) % 181

theorem splitAndGuards :
    (List.range 12).all (fun n => 181%(n+2) != 0) = true ∧
    (0 :: 1 :: xi).Nodup ∧ (132 : Int) % 181 ≠ 0 ∧ (420 : Int) % 181 ≠ 0 ∧
    xi.all (fun x =>
      jacobi x % 181 == 0 &&
      eval (cardinalNumerator x) x % 181 != 0 && jf42 x % 181 != 0) = true :=
  by decide

theorem allGates :
    xi.map gate = [117,68,131,8,30] ∧
    (xi.map gate).foldl (fun a b => (a*b)%181) 1 = 70 := by decide

end ERK12.FiveHeadConstantSeventeenTail
