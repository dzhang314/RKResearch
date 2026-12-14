module

public import RKCert.ReviewedNative.NativeModularRootLift
public import RKCert.ReviewedNative.IntegerKroneckerTransfer
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Transfer one modular nonvanishing test to all characteristic-zero
roots of a monic integral Horner polynomial. No separation hypothesis. -/
namespace RKResearch.Certified.IntegerPolyRootReplay

open Polynomial hiding eval
open RKResearch.Certified.Graded.NativeModularRootLift (with_integral_reduction)

private theorem coeff_eval_X (m : ZP) (i : ℕ) :
    (eval m (X : ℤ[X])).coeff i = m.getD i 0 := by
  induction m generalizing i with
  | nil => rw [eval, coeff_zero, List.getD_nil]
  | cons a m ih =>
    have ca : (a : ℤ[X]) = C a := by simpa only [Int.cast_id] using (Polynomial.C_eq_intCast (R := ℤ) a).symm
    cases i with
    | zero => simp only [eval, ca, coeff_add, coeff_C_zero, coeff_X_mul_zero,
        add_zero, List.getD_cons_zero]
    | succ i => simp only [eval, ca, coeff_add, coeff_C_succ, coeff_X_mul, zero_add,
        List.getD_cons_succ, ih]

theorem eval_X_monic {m : ZP} {d : ℕ} (length : m.length ≤ d+1) (top : m.getD d 0 = 1) :
    (eval m (X : ℤ[X])).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one d ((Kronecker.horner_degree (R := ℤ) m).trans ?_) ?_
  · omega
  · rwa [coeff_eval_X]

universe u

theorem eval_nonzero_of_prime_gate {p : ℕ} (prime : p.Prime)
    {m : ZP} (monic : (eval m (X : ℤ[X])).Monic) (e : Packing.Expr)
    (gate : ∀ (F : Type u) [Field F] [CharP F p] {z : F},
      eval m z = 0 → Packing.read z e ≠ 0)
    {K : Type u} [Field K] [CharZero K] {y : K} (root : eval m y = 0) :
    Packing.read y e ≠ 0 := by
  intro hz
  have iy : IsIntegral ℤ y := by
    refine ⟨eval m (X : ℤ[X]), monic, ?_⟩
    change ((aeval y).toRingHom) (eval m X) = 0
    rw [Kronecker.map_horner]
    change eval m (aeval y (X : ℤ[X])) = 0
    rw [aeval_X, root]
  let C₀ := integralClosure ℤ K
  let a : C₀ := ⟨y, iy⟩
  let f : C₀ →+* K := algebraMap C₀ K
  have fi : Function.Injective f := fun _ _ h => Subtype.ext h
  have fa : f a = y := rfl
  have inroot : eval m a = 0 := by
    apply fi
    rw [Kronecker.map_horner, fa, root, map_zero]
  have inbad : eval (Packing.data e) a = 0 := by
    apply fi
    rw [Kronecker.map_horner, fa, Packing.data_eval, hz, map_zero]
  refine with_integral_reduction K p prime ?_
  intro F _ _ reduce
  have rootF := congrArg reduce inroot
  have badF := congrArg reduce inbad
  rw [Kronecker.map_horner, map_zero] at rootF
  rw [Kronecker.map_horner, map_zero, Packing.data_eval] at badF
  exact (gate F rootF) badF

end RKResearch.Certified.IntegerPolyRootReplay
