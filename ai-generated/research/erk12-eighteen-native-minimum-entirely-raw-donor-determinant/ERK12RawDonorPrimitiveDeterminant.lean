module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open scoped Matrix
variable {K : Type*} [CommRing K]

/-- Cleared primitive of X^(k+1) (X-x) (X-y) at t.
The column scales for k=0,1,2 are 12,60,60. -/
def earlyRawDonorRead (x y t : K) (k : Fin 3) : K :=
  if k=0 then 3*t^4-4*(x+y)*t^3+6*x*y*t^2 else
  if k=1 then 12*t^5-15*(x+y)*t^4+20*x*y*t^3 else
    10*t^6-12*(x+y)*t^5+15*x*y*t^4

def earlyRawDonorMatrix (x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  fun j k=>earlyRawDonorRead x y (if j=0 then x else if j=1 then y else z) k

/-- The complete factored three-donor score determinant, as an
identity of commutative rings. No tableau hypothesis is used. -/
theorem early_raw_donor_det (x y z : K) :
    (earlyRawDonorMatrix x y z).det =
      60*x^3*y^3*z^2*(x-y)^3*(x-z)^2*(y-z)^2 := by
  rw [Matrix.det_fin_three]
  norm_num [earlyRawDonorMatrix,earlyRawDonorRead]
  <;> ring

#print axioms early_raw_donor_det

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
