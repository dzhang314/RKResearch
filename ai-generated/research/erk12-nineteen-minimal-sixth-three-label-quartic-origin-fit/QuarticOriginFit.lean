module

public import Init

@[expose] public section

namespace RKResearch.ERK12.QuarticOriginFit

def coeff : List Int := [1, -42, 420, -1680, 3150, -2772, 924]
def scaledMoments : List Int :=
  (List.range 6).map fun j =>
    ((List.range 7).map fun i =>
      (coeff[i]?).getD 0 * (27720 / Int.ofNat (i+j+1))).sum

theorem denominators_clear :
    (List.range 12).all (fun i => 27720 % (i+1) == 0) = true := by decide
theorem legendre_moments :
    scaledMoments = [0,0,0,0,0,0] ∧ coeff[0]? = some 1 ∧
    coeff[6]? = some 924 := by decide

theorem actual_mixed_grades :
    3+(4+4)=11 ∧ 5+6=11 ∧ 4+1=5 ∧ 5+1=6 := by decide

theorem exact_fit_counts (n healthy : Nat) (hn : 10 ≤ n)
    (hh : 4 ≤ healthy) (hcap : n + healthy + 2 ≤ 16) :
    n = 10 ∧ healthy = 4 := by omega

end RKResearch.ERK12.QuarticOriginFit
