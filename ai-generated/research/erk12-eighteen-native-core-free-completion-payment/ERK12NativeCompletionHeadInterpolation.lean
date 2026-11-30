module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- The degree-five scalar input supplies a linear list of
target values for the actual polynomial head. -/
def fiveCompletionNodeValues (mark : K → K) : K[X] →ₗ[K] (K → K) where
  toFun f a := -(f.eval a)/mark a
  map_add' := by
    intro f g
    ext a
    simp only [eval_add,Pi.add_apply,div_eq_mul_inv]
    ring
  map_smul' := by
    intro z f
    ext a
    simp only [eval_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,div_eq_mul_inv]
    ring

/-- Linear attachment of a degree-four head to five independent
scalar model reads, using the literal nonzero opening head values. -/
def fiveCompletionInputHead (M : Finset K) (mark : K → K) : K[X] →ₗ[K] K[X] :=
  (Lagrange.interpolate M id).comp (fiveCompletionNodeValues mark)

theorem five_completion_head_degree (M : Finset K) (five : M.card=5) (mark : K → K) (f : K[X]) :
    (fiveCompletionInputHead M mark f).degree < ↑(5:ℕ) := by
  change (Lagrange.interpolate M id (fun a : K=>-(f.eval a)/mark a)).degree < ↑(5:ℕ)
  have h := Lagrange.degree_interpolate_lt (s:=M) (v:=id)
    (fun a : K=>-(f.eval a)/mark a) (Set.injOn_id (M:Set K))
  simpa only [five] using h

theorem five_completion_head_read (M : Finset K) (mark : K → K) (f : K[X]) {a : K} (mem : a∈M) :
    (fiveCompletionInputHead M mark f).eval a=-(f.eval a)/mark a := by
  change (Lagrange.interpolate M id (fun t : K=>-(f.eval t)/mark t)).eval a=_
  exact Lagrange.eval_interpolate_at_node (s:=M) (v:=id)
    (fun t : K=>-(f.eval t)/mark t) (Set.injOn_id (M:Set K)) mem

theorem five_completion_head_clears_model (M : Finset K) (mark : K → K) (f : K[X])
    {a : K} (mem : a∈M) (markNZ : mark a≠0) :
    f.eval a+(fiveCompletionInputHead M mark f).eval a*mark a=0 := by
  rw [five_completion_head_read M mark f mem,div_mul_cancel₀ _ markNZ,add_neg_cancel]

def fiveCompletionZeroClockRead (M : Finset K) (mark : K → K) : K[X] →ₗ[K] K :=
  (leval (0:K)).comp (fiveCompletionInputHead M mark)

theorem fiveCompletionZeroClockRead_apply (M : Finset K) (mark : K → K) (f : K[X]) :
    fiveCompletionZeroClockRead M mark f=(fiveCompletionInputHead M mark f).eval 0 := rfl

#print axioms five_completion_head_degree
#print axioms five_completion_head_clears_model

end
end RKResearch.Certified.Graded.ERK12
end
