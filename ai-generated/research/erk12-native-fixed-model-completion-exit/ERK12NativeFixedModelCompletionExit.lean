module
public import ERK12NativeCompletionNonzeroRead
public import ERK12NativeCompletionZeroRead
public import ERK12NativeFixedCompletionJacobi
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- On the five true fixed ERK12 nodes, a full-support paid
linear or quadratic head family cannot complete a model clock.
Neither zero top commutator reads nor an endpoint assumption
are silently eliminated. -/
theorem fixed_full_support_small_completion_false
    {M : Finset K} (five : M.card=5)
    (model : ∀ x ∈ M,originalLobattoClockD x=0)
    {a : K} (am : a ∈ M) {z : K→K} {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2)
    (nz : ∀ x ∈ M,z x ≠ 0) (F : AnchoredDerivativeFamily M a z s) : False := by
  let D := fixedCompletionD (K:=K)
  have root (x : K) (xm : x ∈ M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (model x xm)
  have dates (x : K) (xm : x ∈ M) : x ≠ 0 ∧ x ≠ 1 := by
    have r := model x xm
    constructor
    · intro h
      rw [h] at r
      norm_num [originalLobattoClockD] at r
    · intro h
      rw [h] at r
      norm_num [originalLobattoClockD] at r
  by_cases off : ∀ j : ℕ,j<s → (F.liftPoly ((X:K[X])^j)).coeff 4=0
  · exact full_support_small_completion_zero_reads_false five D fixed_completion_D_monic
      fixed_completion_D_degree root (dates a am).1 am hs (fun x hx=>⟨(dates x hx).1,nz x hx⟩) F off
  · obtain ⟨j,bad⟩ := not_forall.mp off
    have js : j<s := by
      by_contra jno
      exact bad (fun h=>(jno h).elim)
    have active : (F.liftPoly ((X:K[X])^j)).coeff 4 ≠ 0 := fun h=>bad (fun _=>h)
    exact full_support_small_completion_nonzero_read_false five D fixed_completion_D_monic
      fixed_completion_D_degree root dates (fun x hx=>fixed_completion_D_simple x (root x hx))
      (fun x hx=>fixed_completion_Jacobi_read x (root x hx)) am hs nz F j js active

#print axioms fixed_full_support_small_completion_false
end
end RKResearch.Certified.Graded.ERK12
end
