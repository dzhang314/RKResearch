module

public import Mathlib.LinearAlgebra.Pi
import Lean.Elab.Tactic.Omega

public section

/-! # Constant shift rows of a consecutive-state chain

The shift equations are independent because one can prescribe all their
right-hand sides while fixing the first state arbitrarily. This remains
true when the first state is restricted to a complement of a dead axis. -/

namespace RKResearch.Certified.Graded.Chronological

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Read every constant equation (P r_{i+1}-T r_i) of a shifted chain. -/
@[expose] def chainShiftRows (P T : U →ₗ[K] V) (t : ℕ) : (Fin (t+1) → U) →ₗ[K] (Fin t → V) :=
  LinearMap.pi fun i =>
    P.comp (LinearMap.proj i.succ) - T.comp (LinearMap.proj i.castSucc)

/-- A surjective read P allows any shift right sides, with the first
state prescribed in advance. -/
theorem chainShiftRows_lift (P T : U →ₗ[K] V) (onto : Function.Surjective P)
    (t : ℕ) (u : U) (y : Fin t → V) :
    ∃ r : Fin (t+1) → U, r 0 = u ∧ chainShiftRows P T t r = y := by
  classical
  choose read right using onto
  let r (n : ℕ) : U := Nat.rec u
    (fun i w => read ((if h : i < t then y ⟨i,h⟩ else 0) + T w)) n
  refine ⟨fun i => r i.val,rfl,?_⟩
  funext i
  change P (read ((if h : i.val < t then y ⟨i.val,h⟩ else 0) + T (r i.val))) - T (r i.val) = _
  simp only [i.isLt,dite_true,right,add_sub_cancel_right]

/-- Surjectivity of the constant rows persists after restricting the
initial state to any subspace, as in the quotient-by-common-kernel
construction. -/
theorem chainShiftRows_restrict_onto (P T : U →ₗ[K] V) (onto : Function.Surjective P)
    (t : ℕ) (S : Submodule K U) :
    Function.Surjective ((chainShiftRows P T t).domRestrict
      (S.comap (LinearMap.proj (0 : Fin (t+1))))) := by
  intro y
  obtain ⟨r,head,read⟩ := chainShiftRows_lift P T onto t 0 y
  exact ⟨⟨r,show r 0 ∈ S by rw [head]; exact S.zero_mem⟩,read⟩

end RKResearch.Certified.Graded.Chronological
