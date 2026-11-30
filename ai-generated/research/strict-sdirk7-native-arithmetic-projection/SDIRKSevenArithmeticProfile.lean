module
public import SDIRKSevenBorderPencil
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped BigOperators Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {z : K}

/-- The literal scalar A-phase quadratic and its two local pivots. -/
def arithmeticH (s X : K) : K :=
  s^2*(s-1) - s*(s-2)*(2*s-1)*X + ((s-2)*(s-1)^2/2)*X^2

def arithmeticD (s : K) : K := -2+s+4*s^2-s^3

def arithmeticKappa (s : K) : K := 1+2*s-s^2

def arithmeticCoeffs (s : K) : Fin 3 → K :=
  ![s^2*(s-1), -s*(s-2)*(2*s-1), (s-2)*(s-1)^2/2]

/-- Reflect a quadratic by the actual change of variable `X ↦ z-X`. -/
def reflectedCoeffs (z : K) (p : Fin 3 → K) : Fin 3 → K :=
  ![p 0+z*p 1+z^2*p 2, -p 1-2*z*p 2, p 2]

def arithFront (s : K) : Fin 3 → K := (arithmeticH s 1)⁻¹ • arithmeticCoeffs s

def arithRear (z s : K) : Fin 3 → K :=
  (arithmeticH s 1)⁻¹ • reflectedCoeffs z (arithmeticCoeffs s)

lemma eval_arithmeticCoeffs (s : K) (x : Fin 3 → K) (i : Fin 3) :
    quadraticEval x (arithmeticCoeffs s) i = arithmeticH s (x i) := by
  rw [quadraticEval_apply, Fin.sum_univ_three]
  change (x i)^0 * (s^2*(s-1)) + (x i)^1 * (-s*(s-2)*(2*s-1)) +
    (x i)^2 * ((s-2)*(s-1)^2/2) = _
  unfold arithmeticH
  ring

omit [CharZero K] in
lemma eval_reflectedCoeffs (z : K) (p x : Fin 3 → K) (i : Fin 3) :
    quadraticEval x (reflectedCoeffs z p) i = quadraticEval (fun j => z-x j) p i := by
  rw [quadraticEval_apply, quadraticEval_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  change (x i)^0*(p 0+z*p 1+z^2*p 2) + (x i)^1*(-p 1-2*z*p 2) + (x i)^2*p 2 =
    (z-x i)^0*p 0+(z-x i)^1*p 1+(z-x i)^2*p 2
  ring

lemma eval_arithFront (s : K) (x : Fin 3 → K) (i : Fin 3) :
    quadraticEval x (arithFront s) i = arithmeticH s (x i) / arithmeticH s 1 := by
  simp only [arithFront, map_smul, Pi.smul_apply, smul_eq_mul, eval_arithmeticCoeffs, div_eq_mul_inv]
  ring

lemma eval_arithRear (z s : K) (x : Fin 3 → K) (i : Fin 3) :
    quadraticEval x (arithRear z s) i = arithmeticH s (z-x i) / arithmeticH s 1 := by
  simp only [arithRear, map_smul, Pi.smul_apply, smul_eq_mul, eval_reflectedCoeffs,
    eval_arithmeticCoeffs, div_eq_mul_inv]
  ring

lemma arithmeticH_one (s : K) : arithmeticH s 1 = arithmeticD s/2 := by
  unfold arithmeticH arithmeticD
  ring

lemma arithmeticH_firstAdvance (s : K) : arithmeticH s (1+s) = arithmeticD s/2 * arithmeticKappa s := by
  unfold arithmeticH arithmeticD arithmeticKappa
  ring

/-- Exact third arithmetic sample. The equation is usable without any
quadratic leading-coefficient hypothesis. -/
lemma arithmeticH_secondAdvance (s r : K) (ht : arithmeticD s*r=2*s*(3*s-2)) :
    arithmeticH s (1+2*s) = arithmeticD s/2 * (arithmeticKappa (2*s)+2*s*r) := by
  unfold arithmeticH arithmeticD arithmeticKappa at *
  linear_combination -s*ht

lemma arithmeticD_ne_zero (s r : K) (hs : s≠0) (ht : arithmeticD s*r=2*s*(3*s-2)) :
    arithmeticD s ≠ 0 := by
  intro hd
  have hh : 2*s*(3*s-2)=0 := by simpa [hd] using ht.symm
  have hl : 3*s-2=0 := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hs)
  have he : s=(2:K)/3 := by linear_combination (1/3:K)*hl
  norm_num [he, arithmeticD] at hd

/-- Exact local A-phase read from the scalar chronology. The rear bank
uses its own reflected clock and the actual seed divided by the terminal
seed. No reversed ordinary order hypothesis is part of this interface. -/
structure ArithmeticRead (s r : K) (g : Fin 3 → K) : Prop where
  tapLaw : arithmeticD s*r=2*s*(3*s-2)
  seed0 : g 0=1
  seed1 : g 1=arithmeticKappa s
  seed2 : g 2=arithmeticKappa (2*s)+2*s*r

theorem ArithmeticRead.normalizer_ne_zero {s r : K} {g : Fin 3 → K}
    (h : ArithmeticRead s r g) (hs : s≠0) : arithmeticH s 1≠0 := by
  rw [arithmeticH_one]
  exact div_ne_zero (arithmeticD_ne_zero s r hs h.tapLaw) (by norm_num)

/-- The three normalized seed samples are precisely the arithmetic profile.
The actual nonzero tap is not canceled in this scalar bridge. -/
theorem ArithmeticRead.seed_eq {s r : K} {g : Fin 3 → K}
    (h : ArithmeticRead s r g) (hs : s≠0) (i : Fin 3) :
    g i=arithmeticH s (1+(i.val:K)*s)/arithmeticH s 1 := by
  apply (eq_div_iff (h.normalizer_ne_zero hs)).mpr
  have cover : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide
  rcases cover i with h₀ | h₁ | h₂
  · rw [h₀, show (0:Fin 3).val=0 by decide, Nat.cast_zero, h.seed0, zero_mul, add_zero, one_mul]
  · rw [h₁, show (1:Fin 3).val=1 by decide, Nat.cast_one, h.seed1, one_mul,
      arithmeticH_firstAdvance, arithmeticH_one, mul_comm]
  · have e : (((2:Fin 3).val):K) = (2:K) := by norm_num
    rw [h₂,e,h.seed2,arithmeticH_secondAdvance s r h.tapLaw,arithmeticH_one,mul_comm]

/-- The exact scalar data still owed by the native chronology on the two
literal arithmetic banks. The two spacings can differ; equal spacings
within each chronology refers to its own three labels. -/
structure ArithmeticFace (z u v rF rR : K) (A : Matrix (Fin 8) (Fin 8) K) : Prop where
  u_ne : u≠0
  v_ne : v≠0
  frontClock : ∀ i : Fin 3, clock z A (frontStage i)=1+(i.val:K)*u
  rearClock : ∀ i : Fin 3, clock z A (rearStage i)=z-1-(i.val:K)*v
  frontRead : ArithmeticRead u rF (fun i => seed z A (frontStage i))
  rearRead : ArithmeticRead v rR (fun i => (endScale z A)⁻¹ * seed z A (rearStage i))

omit [CharZero K] in
lemma quadraticEval_injective (x : Fin 3 → K) (hx : Function.Injective x) :
    Function.Injective (quadraticEval x) := by
  intro p q h
  simpa only [interpolate_eval] using congrArg (interpolate x hx) h

/-- The actual front interpolant equals the displayed normalized H profile. -/
theorem frontProfile_arithmetic {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) : frontProfiles bank 2=arithFront u := by
  apply quadraticEval_injective _ bank.frontDistinct
  change quadraticEval (bankClock z A frontStage)
    (trace z A frontStage bank.frontDistinct (seedSquare z A)) = _
  rw [evaluate_trace_square frontStage bank.frontDistinct bank.frontNonzero]
  funext i
  rw [eval_arithFront]
  change seed z A (frontStage i)=arithmeticH u (clock z A (frontStage i))/arithmeticH u 1
  rw [face.frontClock]
  exact face.frontRead.seed_eq face.u_ne i

/-- The actual rear interpolant equals the displayed reflected normalized
H profile, using the physical terminal seed. -/
theorem rearProfile_arithmetic {u v rF rR : K} (bank : LiteralBanks z A)
    (face : ArithmeticFace z u v rF rR A) : rearProfiles bank 2=arithRear z v := by
  apply quadraticEval_injective _ bank.rearDistinct
  rw [evaluate_rear_seed_profile]
  funext i
  rw [eval_arithRear]
  change (endScale z A)⁻¹ * seed z A (rearStage i) =
    arithmeticH v (z-clock z A (rearStage i))/arithmeticH v 1
  rw [face.rearClock, show z-(z-1-(i.val:K)*v)=1+(i.val:K)*v by ring]
  exact face.rearRead.seed_eq face.v_ne i

#print axioms ArithmeticRead.seed_eq
#print axioms frontProfile_arithmetic
#print axioms rearProfile_arithmetic

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
