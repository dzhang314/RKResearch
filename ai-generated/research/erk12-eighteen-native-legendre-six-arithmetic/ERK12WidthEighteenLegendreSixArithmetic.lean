module
public import Init

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

/-- Exact ascending integer coefficients of shifted Legendre P6. -/
def minimumLegendreSixCoeff (j : Fin 7) : Int :=
  match j.val with
  | 0 => 1
  | 1 => -42
  | 2 => 420
  | 3 => -1680
  | 4 => 3150
  | 5 => -2772
  | _ => 924

/-- Each denominator is one of 1 through 12 and divides 27720,
so this is precisely the cleared k-th ordinary moment. -/
def minimumLegendreSixClearedMoment (k : Fin 6) : Int :=
  (List.ofFn fun j : Fin 7 =>
    minimumLegendreSixCoeff j * Int.ofNat (27720 / (k.val + j.val + 1))).sum

theorem minimum_legendre_six_cleared_moments (k : Fin 6) :
    minimumLegendreSixClearedMoment k = 0 :=
  (by decide : ∀ k : Fin 6, minimumLegendreSixClearedMoment k = 0) k

#print axioms minimum_legendre_six_cleared_moments

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
