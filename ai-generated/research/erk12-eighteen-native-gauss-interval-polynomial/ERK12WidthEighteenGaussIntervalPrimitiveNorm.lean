module
public import ERK12WidthEighteenGaussIntervalFactor
public import RKCert.ReviewedNative.GradedPrimitives
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

open Polynomial
noncomputable section

/-- Real primitive coefficient weights, with the offset for a
preexisting power of X and a single global scale 60. -/
def primitiveNormReal : Nat → List ℝ → List ℝ
  | _, []=>[]
  | m, a::p=>((60:ℝ)/((m+2:Nat):ℝ)*a)::primitiveNormReal (m+1) p

def primitiveNormTape : Nat → List I → List I
  | _, []=>[]
  | m, a::p=>mul (point (Int.ofNat (60/(m+2)))) a::primitiveNormTape (m+1) p

theorem primitive_norm_tape_eq_zip (m : Nat) (p : List I) :
    primitiveNormTape m p = (List.range' m p.length).zipWith
      (fun k a=>mul (point (Int.ofNat (60/(k+2)))) a) p := by
  induction p generalizing m with
  | nil => simp [primitiveNormTape]
  | cons a p ih =>
    rw [List.length_cons,List.range'_succ]
    change mul (point (Int.ofNat (60/(m+2)))) a::primitiveNormTape (m+1) p =
      mul (point (Int.ofNat (60/(m+2)))) a::
        (List.range' (m+1) p.length).zipWith (fun k a=>mul (point (Int.ofNat (60/(k+2)))) a) p
    rw [ih]

private theorem primitive_norm_int_cast (m : Nat) (small : m≤4) :
    ((Int.ofNat (60/(m+2)):Int):ℝ) = (60:ℝ)/((m+2:Nat):ℝ) := by
  have cases : m=0∨m=1∨m=2∨m=3∨m=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem primitive_norm_holds {p : List I} {q : List ℝ} (h : CoeffsHold p q)
    (m : Nat) (bound : m+p.length≤5) :
    CoeffsHold (primitiveNormTape m p) (primitiveNormReal m q) := by
  induction h generalizing m with
  | nil => exact .nil
  | @cons a x p q hh ht ih =>
    have small : m≤4 := by simp only [List.length_cons] at bound; omega
    have unit : Holds (point (Int.ofNat (60/(m+2)))) ((60:ℝ)/((m+2:Nat):ℝ)) := by
      rw [←primitive_norm_int_cast m small]
      exact point_holds _
    exact .cons (mul_holds unit hh) (ih (m+1) (by simp only [List.length_cons] at bound; omega))

private theorem coeff_poly_monomial_front (m : Nat) (a : ℝ) (p : List ℝ) :
    X^(m+1)*coeffPoly (a::p)=monomial (m+1) a+X^(m+2)*coeffPoly p := by
  rw [coeffPoly,mul_add,X_pow_mul_C,C_mul_X_pow_eq_monomial]
  congr 1
  rw [←mul_assoc,←pow_succ]

/-- The exact analytic meaning of the real tape's coefficient
normalization. The exponent shift pays the initial factor X. -/
theorem primitive_norm_eval_shift (m : Nat) (p : List ℝ) (x : ℝ) :
    60*(primitive (X^(m+1)*coeffPoly p)).eval x =
      x^(m+2)*(coeffPoly (primitiveNormReal m p)).eval x := by
  induction p generalizing m with
  | nil => simp [coeffPoly,primitiveNormReal]
  | cons a p ih =>
    rw [coeff_poly_monomial_front,map_add,eval_add,mul_add,primitive_monomial,eval_monomial]
    rw [show (m+1+1:Nat)=m+2 from rfl,ih (m+1)]
    simp only [primitiveNormReal,coeffPoly,eval_add,eval_C,eval_mul,eval_X]
    rw [show x^(m+1+2)=x^(m+2)*x by rw [←pow_succ]]
    simp only [div_eq_mul_inv]
    ring

/-- The exact Horner program for a bounded coefficient list, prior
to selecting and assigning any Gaussian roots. -/
theorem primitive_horner_holds {a : I} {x : ℝ} (ha : Holds a x)
    {p : List I} {q : List ℝ} (h : CoeffsHold p q) (bound : p.length≤5) :
    Holds (mul (mul a a) (GaussIntervals.eval a ((List.range p.length).zipWith
      (fun k z=>mul (point (Int.ofNat (60/(k+2)))) z) p)))
      (60*(primitive (X*coeffPoly q)).eval x) := by
  have norm := primitive_norm_holds h 0 (by simpa only [zero_add] using bound)
  have e : primitiveNormTape 0 p=(List.range p.length).zipWith
      (fun k z=>mul (point (Int.ofNat (60/(k+2)))) z) p := by
    rw [primitive_norm_tape_eq_zip,←List.range_eq_range']
  rw [←e,show (X:ℝ[X])=X^(0+1:Nat) by simp,primitive_norm_eval_shift 0]
  simpa only [zero_add,pow_two] using mul_holds (mul_holds ha ha) (eval_holds ha norm)

#print axioms primitive_norm_holds
#print axioms primitive_norm_eval_shift
#print axioms primitive_horner_holds

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
end
