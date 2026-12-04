module

public import RKCert.ReviewedNative.SDIRK8LegendreDistinctPairs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre
open RKResearch Graded MidpointFour
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- Coefficients of the divided difference with one clock fixed. -/
def quarticDD (y : K) : Fin 4 → K :=
  ![70*y^3-140*y^2+90*y-20,70*y^2-140*y+90,70*y-140,70]

def cubicDD (y : K) : Fin 3 → K :=
  ![20*y^2-30*y+12,20*y-30,20]

def quadraticDD (a : Fin 3 → K) (y : K) : Fin 2 → K :=
  ![a 1+a 2*y,a 2]

def cubicFitDD (a : Fin 4 → K) (y : K) : Fin 3 → K :=
  ![a 1+a 2*y+a 3*y^2,a 2+a 3*y,a 3]

variable {I : Type*} [Fintype I]

theorem quarticDD_read (A : Matrix I I K) (i : I) (y : K) :
    (nodes A i-y)*coeffEval A 3 (quarticDD y) i=gauss (nodes A i)-gauss y := by
  simp only [coeffEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normTree_clockTree]
  norm_num [quarticDD,gauss,Fin.sum_univ_succ]; ring

theorem cubicDD_read (A : Matrix I I K) (i : I) (y : K) :
    (nodes A i-y)*coeffEval A 2 (cubicDD y) i=cubicTrace (nodes A i)-cubicTrace y := by
  simp only [coeffEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normTree_clockTree]
  norm_num [cubicDD,cubicTrace,Fin.sum_univ_succ]; ring

theorem quadraticDD_read (A : Matrix I I K) (i j : I) (a : Fin 3 → K) :
    (nodes A i-nodes A j)*coeffEval A 1 (quadraticDD a (nodes A j)) i=
      coeffEval A 2 a i-coeffEval A 2 a j := by
  simp only [coeffEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normTree_clockTree]
  norm_num [quadraticDD,Fin.sum_univ_succ]; ring

theorem cubicFitDD_read (A : Matrix I I K) (i j : I) (a : Fin 4 → K) :
    (nodes A i-nodes A j)*coeffEval A 2 (cubicFitDD a (nodes A j)) i=
      coeffEval A 3 a i-coeffEval A 3 a j := by
  simp only [coeffEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normTree_clockTree]
  norm_num [cubicFitDD,Fin.sum_univ_succ]; ring

theorem affineDD_read (A : Matrix I I K) (i j : I) (a : Fin 2 → K) :
    (nodes A i-nodes A j)*a 1=coeffEval A 1 a i-coeffEval A 1 a j := by
  simp only [coeffEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normTree_clockTree]
  norm_num [Fin.sum_univ_succ]; ring

theorem quadratic_fit_read (A : Matrix I I K) (i : I) (a : Fin 3 → K) :
    coeffEval A 2 a i=a 0+a 1*nodes A i+a 2*(nodes A i)^2 := by
  simp only [coeffEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normTree_clockTree]
  norm_num [Fin.sum_univ_succ]; ring

section Trace
variable [CharZero K]
variable {A : Matrix I I K} {b : I → K}

theorem quarticDD_moment (o : HasOrder 8 A b) (y : K) :
    probe A b 0 (coeffEval A 3 (quarticDD y))=
      70*y^3-105*y^2+(130/3)*y-25/6 := by
  rw [probe_coeffEval o (by decide)]
  norm_num [quarticDD,Fin.sum_univ_succ]; ring

theorem cubicDD_moment (o : HasOrder 8 A b) (y : K) :
    probe A b 0 (coeffEval A 2 (cubicDD y))=20*y^2-20*y+11/3 := by
  rw [probe_coeffEval o (by decide)]
  norm_num [cubicDD,Fin.sum_univ_succ]; ring

/-- A fixed polynomial identity for the scalar trace of the separator.
No positivity or numerical quadrature is used. -/
theorem separator_trace_identity (y : K) :
    cubicTrace y*(70*y^3-105*y^2+(130/3)*y-25/6)-
      gauss y*(20*y^2-20*y+11/3)=1/2 := by
  unfold cubicTrace gauss
  ring

end Trace
end RKResearch.Certified.Graded.DepthNine.Legendre
