module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01CompactCircuit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01GradedModel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01SixData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact candidate claim is the reflected equality, not a
residue substitution. All normalization powers are explicit.
The finite fit is deliberately still a hypothesis here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open IntegerPolyRootReplay
open VerticalCenter1Model (centerOneCubic)

def a01ReflectedNumerator : A01Scaled := a01ScaledEval a01PhysCircuit
def a01ComparisonExponent : ℕ := max 42 a01ReflectedNumerator.exponent

def a01CandidateFit : Prop :=
  a01ScaleUp a01ComparisonExponent a01ReflectedNumerator =
    a01SixMul (a01SixCast ((1470:ℤ)^(a01ComparisonExponent-42)*((2:ℤ)^46*7^4))) candidateA01Exact

theorem actual_A01_exact_candidate_of_fit {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (live : a≠0)
    (fit : a01CandidateFit) :
    (1470:R)^42*centerOneUnscaledA01 a u=
      a01SixRead ((1470:R)*a) u candidateA01Exact := by
  let n:=a01ComparisonExponent
  let s : R := (2:R)^46*7^4
  let d : R := 1470
  have h₄₂ : 42≤n := le_max_left _ _
  have hn : a01ReflectedNumerator.exponent≤n := le_max_right _ _
  have hcalc : A01Fits a u a01ReflectedNumerator (centerOneA01 a u) := by
    have h:=a01_scaled_eval_fits a u clean cubic a01PhysCircuit
    rw [a01_phys_circuit_read,←center_one_A01_eq_e02 a u clean cubic live] at h
    exact h
  have hread : a01SixRead (d*a) u (a01ScaleUp n a01ReflectedNumerator)=
      d^n*centerOneA01 a u := a01_scale_up_read a u clean cubic hcalc hn
  have fit' : a01ScaleUp n a01ReflectedNumerator=
      a01SixMul (a01SixCast ((1470:ℤ)^(n-42)*((2:ℤ)^46*7^4))) candidateA01Exact := fit
  have he:=congrArg (a01SixRead ((1470:R)*a) u) fit'
  simp only [a01_six_read_mul a u clean cubic,a01_six_read_cast,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at he
  have joined : d^n*centerOneA01 a u=
      (d^(n-42)*s)*a01SixRead (d*a) u candidateA01Exact :=
    hread.symm.trans he
  have ds : d^(n-42)*s≠0 := by
    have hd : d≠0 := by norm_num [d]
    have h2 : (2:R)≠0 := by norm_num
    have h7 : (7:R)≠0 := by norm_num
    exact mul_ne_zero (pow_ne_zero _ hd)
      (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7))
  apply mul_left_cancel₀ ds
  change (d^(n-42)*s)*(d^42*centerOneUnscaledA01 a u)=_
  calc
    _=(d^(n-42)*d^42)*(s*centerOneUnscaledA01 a u) := by ring
    _=d^n*centerOneA01 a u := by
      rw [←pow_add,Nat.sub_add_cancel h₄₂]
      rfl
    _=_ := joined

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
