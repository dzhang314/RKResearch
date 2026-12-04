module

public import RKCert.ReviewedNative.SDIRK8LegendrePencilInterpolation
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre
open DelayedRatio Opening Interpolation

variable {K : Type*} [Field K]

/-- Cancel individual output weights only at the three stated physical stages. -/
theorem normalized_three {g v lam : K} (ng : g≠0) (k : feed v≠0)
    (z d a : Fin 3→K) (live : ∀i,z i≠0) (signed : ∀i,z i*d i=lam*a i)
    (zero : a 0=g^2*z 0) (one : a 1=g^2*beta v*z 1)
    (two : feed v*a 2=g^2*thirdNumerator v*z 2) :
    ∀i,d i/g^2=lam*localDefect v i := by
  have ev (i : Fin 3) : a i=g^2*localDefect v i*z i := by
    fin_cases i
    · simpa [localDefect] using zero
    · simpa [localDefect] using one
    · change a 2=g^2*(thirdNumerator v/feed v)*z 2
      field_simp [k]
      linear_combination two
  intro i
  apply (div_eq_iff (pow_ne_zero _ ng)).2
  apply mul_left_cancel₀ (live i)
  have atSite:=signed i
  rw [ev i] at atSite
  linear_combination atSite

/-- A nonzero common mass is earned from just the two corresponding local
defects. In particular these factors do not have to be nonzero after reduction. -/
theorem local_mass_ne [CharZero K] {g v : K} (ng : g≠0) (nv : v≠0) (k : feed v≠0)
    (second : localDefect v 1≠0) (third : localDefect v 2≠0) : mass g v≠0 := by
  have s : beta v≠0:=second
  have t : thirdNumerator v≠0:=fun e=>third (by change thirdNumerator v/feed v=0;rw [e,zero_div])
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero ng nv)))
    (mul_ne_zero (mul_ne_zero k s) t)

def site {I : Type*} (p : Fin 10→I) (j : Fin 3) : I := p ⟨j.val,by omega⟩

end RKResearch.Certified.Graded.DepthNine.Legendre
