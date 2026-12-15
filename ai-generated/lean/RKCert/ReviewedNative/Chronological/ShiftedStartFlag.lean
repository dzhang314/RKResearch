module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

public section

/-! # Stabilization of a shifted-chain start space

The successor read is semilinear and the predecessor read is linear.
A common dead kernel costs no steps; a chain starting outside it forces
stabilization strictly within the codimension of that kernel. -/

namespace RKResearch.Certified.Graded.Chronological

open Module

variable {F V U : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] {σ : F →+* F} [RingHomSurjective σ]
  (A : V →ₛₗ[σ] U) (T : V →ₗ[F] U) (K : Submodule F V)

/-- Starts which admit the indicated number of steps, expressed in
the frame at the initial parameter. -/
def shiftedStarts : ℕ → Submodule F V
  | 0 => K
  | n+1 => K ⊓ ((shiftedStarts n).map A).comap T

@[simp] theorem shiftedStarts_zero : shiftedStarts A T K 0 = K := by rw [shiftedStarts]

theorem mem_shiftedStarts_succ {n : ℕ} {x : V} :
    x ∈ shiftedStarts A T K (n+1) ↔
      x ∈ K ∧ ∃ y ∈ shiftedStarts A T K n, A y = T x := Iff.rfl

private theorem shiftedStarts_succ_le (n : ℕ) :
    shiftedStarts A T K (n+1) ≤ shiftedStarts A T K n := by
  induction n with
  | zero => exact inf_le_left
  | succ n ih =>
    exact inf_le_inf_left K (Submodule.comap_mono (Submodule.map_mono ih))

theorem shiftedStarts_antitone : Antitone (shiftedStarts A T K) :=
  antitone_nat_of_succ_le (shiftedStarts_succ_le A T K)

private theorem le_shiftedStarts {H : Submodule F V} (hK : H ≤ K)
    (hT : H ≤ T.ker) (n : ℕ) : H ≤ shiftedStarts A T K n := by
  cases n with
  | zero => exact hK
  | succ n =>
    intro x hx
    exact (mem_shiftedStarts_succ A T K).mpr
      ⟨hK hx, 0, Submodule.zero_mem _, (map_zero A).trans (hT hx).symm⟩

/-- If a length-`t` chain starts outside the dead subspace, and `t` pays
its codimension in `K`, a nontrivial start space is already fixed at
a step strictly below `t`. -/
theorem exists_shiftedStarts_fixed [FiniteDimensional F V]
    {H : Submodule F V} (leK : H ≤ K) (dead : H ≤ T.ker)
    {t : ℕ} (paid : finrank F K ≤ finrank F H + t)
    (live : ¬ shiftedStarts A T K t ≤ H) :
    ∃ a < t, H < shiftedStarts A T K a ∧
      shiftedStarts A T K (a+1) = shiftedStarts A T K a := by
  have hle (n : ℕ) := le_shiftedStarts A T K leK dead n
  have hant := shiftedStarts_antitone A T K
  have ht : H < shiftedStarts A T K t := lt_of_le_not_ge (hle t) live
  by_contra! hn
  have shrink (n : ℕ) (hn' : n < t) :
      finrank F (shiftedStarts A T K (n+1)) < finrank F (shiftedStarts A T K n) := by
    have hp : H < shiftedStarts A T K n := ht.trans_le (hant (Nat.le_of_lt hn'))
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (shiftedStarts_succ_le A T K n) (hn n hn' hp))
  have budget (n : ℕ) (hn' : n ≤ t) :
      finrank F (shiftedStarts A T K n) + n ≤ finrank F K := by
    induction n with
    | zero => exact (Nat.add_zero _).le
    | succ n ih =>
      have hd := shrink n (by omega)
      have hi := ih (by omega)
      omega
  have hf := budget t le_rfl
  have hht := Submodule.finrank_lt_finrank_of_lt ht
  omega

end RKResearch.Certified.Graded.Chronological
