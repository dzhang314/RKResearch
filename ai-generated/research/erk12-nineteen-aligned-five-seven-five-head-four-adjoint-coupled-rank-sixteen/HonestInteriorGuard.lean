module

public import Init

@[expose] public section

namespace ERK12.FiveHeadFourAdjointHonestInterior

def roots : List Int := [52,81,91,101,130]
def jacobi (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x^2+20*x-1
def jacobiDerivative (x : Int) : Int :=
  660*x^4-1320*x^3+900*x^2-240*x+20
def primitive42 (x : Int) : Int :=
  x*x*(792*x^5-2310*x^4+2520*x^3-1260*x*x+280*x-21)

theorem primeCheck : (List.range 12).all (fun n => 181%(n+2) != 0) = true := by decide

theorem split :
    (0 :: 1 :: roots).Nodup ∧ (132 : Int) % 181 ≠ 0 ∧ (42 : Int) % 181 ≠ 0 ∧
    roots.all (fun x => jacobi x % 181 == 0 && jacobiDerivative x % 181 != 0) = true :=
  by decide

theorem primitive :
    primitive42 1 = 1 ∧ roots.map (fun x => primitive42 x % 181) = [166,103,96,10,53] ∧
    (roots.map primitive42).foldl (fun a b => (a*b)%181) 1 = 148 := by decide

end ERK12.FiveHeadFourAdjointHonestInterior
