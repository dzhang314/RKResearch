module

public import AuditSDIRK8FrontProfiles
public import AuditSDIRK8ReflectionMoments
import RKCert.ReviewedNative.SDIRK8LowSkew
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

private theorem profile_plus_increment {K : Type _} [Field K] [CharZero K] (x g : K) :
    (fun k => normalizedInputProfile x g k + normalizedActionProfile x (x*x) g k) =
      let a := (3-x)/2
      ![x, (x^2+g)/2, (x^3+(x+a)*g)/3, a*g] := by
  funext k
  simp only [normalizedInputProfile, normalizedActionProfile, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat]
  fin_cases k
  · change 1+(x-1) = x
    ring
  · change x+((1 : K)/2*(x*x+g)-x) = (x^2+g)/2
    ring
  · change x*x+((1 : K)/3*(x*(x*x)+(x+(1 : K)/2*(3-x))*g)-x*x) =
      (x^3+(x+(3-x)/2)*g)/3
    ring
  · change g+((1 : K)/2*(3-x)-1)*g = (3-x)/2*g
    ring

/-- Entrywise symmetry of the actual four-by-four read TᵀS(R), with
S(R) formed by reflecting and weighting the rows of the prescribed increments.
No full matrix action or basis inverse is needed. -/
theorem eval_selected_low_read_symmetric {K : Type _} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (pure : ∀ n : ℕ, n ≤ 4 →
      (∑ i : Fin 10, qEval (rawWeightOf tableau i) y * qEval (vecAt clocks i.val) y ^ n) =
        qEval z y ^ n / ((n+1 : ℕ) : K))
    (single : ∀ n : ℕ, n ≤ 3 →
      (∑ i : Fin 10, qEval (rawWeightOf tableau i) y * qEval (vecAt selectedDefect i.val) y *
        qEval (vecAt clocks i.val) y ^ n) = 0)
    (G0 : (∑ i : Fin 10, qEval (rawWeightOf tableau i) y *
      (qEval (vecAt selectedDefect i.rev.val) y * qEval (vecAt selectedDefect i.val) y)) = 0)
    (k l : Fin 4) :
    let T (i : Fin 10) (j : Fin 4) := qEval (matAt selectedInputs i.val j.val) y
    let S (i : Fin 10) (j : Fin 4) := qEval (rawWeightOf tableau i.rev) y *
      qEval (matAt selectedActions i.rev.val j.val) y
    (∑ i, T i k*S i l) = ∑ i, T i l*S i k := by
  let b (i : Fin 10) := qEval (rawWeightOf tableau i) y
  let x (i : Fin 10) := qEval (vecAt clocks i.val) y
  let g (i : Fin 10) := qEval (vecAt selectedDefect i.val) y
  let T (i : Fin 10) (j : Fin 4) := qEval (matAt selectedInputs i.val j.val) y
  let R (i : Fin 10) (j : Fin 4) := qEval (matAt selectedActions i.val j.val) y
  have Tin (i : Fin 10) : T i = normalizedInputProfile (x i) (g i) :=
    funext (eval_selected_input_profile root i)
  have Rin (i : Fin 10) : R i = normalizedActionProfile (x i) (x i*x i) (g i) :=
    funext (eval_selected_action_profile root i)
  have hT (i : Fin 10) : T i = ![1,x i,x i^2,g i] := by
    simpa only [normalizedInputProfile, pow_two] using Tin i
  have hA (i : Fin 10) : (fun j => T i j + R i j) =
      let a := (3-x i)/2
      ![x i,(x i^2+g i)/2,(x i^3+(x i+a)*g i)/3,a*g i] := by
    rw [Tin i, Rin i]
    exact profile_plus_increment (x i) (g i)
  have hb (i : Fin 10) : b i.rev = b i :=
    congrArg (fun q => qEval q y) (raw_selected_weight_reflected i)
  have skew := RKResearch.Certified.Graded.reflected_low_increment_symmetric
    (Fin.revPerm : Fin 10 ≃ Fin 10) Fin.rev_involutive b x g (qEval z y)
    hb (eval_selected_clock_reflected root) pure single G0 T R hT hA k l
  have rotate (j m : Fin 4) :
      (∑ i : Fin 10, T i j*(b i.rev*R i.rev m)) =
        ∑ i : Fin 10, b i*T i.rev j*R i m := calc
    _ = ∑ i : Fin 10, T i.rev j*(b i*R i m) := by
      simpa only [Fin.revPerm_apply, Fin.rev_rev] using
        (Equiv.sum_comp (Fin.revPerm : Fin 10 ≃ Fin 10) (fun i => T i j*(b i.rev*R i.rev m))).symm
    _ = _ := Finset.sum_congr rfl (fun i _ => by ring)
  change (∑ i : Fin 10, T i k*(b i.rev*R i.rev l)) =
    ∑ i : Fin 10, T i l*(b i.rev*R i.rev k)
  exact (rotate k l).trans (skew.trans (rotate l k).symm)

end RKResearch.Certified.SDIRK8ACWordWitness
