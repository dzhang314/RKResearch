module
public import ERK12NativeAnchoredScalarAdvance
public import ERK12NativeAnchoredDerivativeFamily
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- An actual forward primitive inclusion, of equal bounded
polynomial degrees on each side, pays every target polynomial.
Only the input primitive needs injectivity; there is no assumed
injectivity of the shifted output when its shift hits a model. -/
theorem anchored_grid_inclusion_pays_every_target
    (M : Finset K) (five : M.card=5) (x0 : ∀ x∈M,x≠0)
    (z : K→K) (a : K) (s : ℕ) (S : Finset K) (ins : S⊆M) (room : s<S.card)
    (support : ∀ x∈S,z x≠0)
    (forward : ∀ P : K[X],P.natDegree≤s → ∃ Q : K[X],Q.natDegree≤s ∧
      ∀ x∈M,(primitive (anchoredGridInput M z P)).eval x=(x-a)*z x*Q.eval x) :
    ∀ P : K[X],P.natDegree≤s → ∃ Q : K[X],Q.natDegree≤s ∧
      ∀ x∈M,(primitive (anchoredGridInput M z Q)).eval x=(x-a)*z x*P.eval x := by
  let N := degreeLT K (s+1)
  let I : N →ₗ[K] (M→K) := ((weightedGridValues M fun _=>1).comp
    (primitive.comp (anchoredGridInput M z))).comp N.subtype
  let O : N →ₗ[K] (M→K) := (weightedGridValues M (fun x=>(x-a)*z x)).comp N.subtype
  let e := degreeLTEquiv K (s+1)
  letI : Module.Finite K N := Module.Finite.of_injective e.toLinearMap e.injective
  have included : I.range≤O.range := by
    rintro _ ⟨p,rfl⟩
    have bound : (p:K[X]).natDegree≤s := (natDegree_le_iff_mem_degreeLT_succ _ _).mpr p.property
    obtain ⟨Q,qd,reads⟩ := forward (p:K[X]) bound
    refine ⟨⟨Q,(natDegree_le_iff_mem_degreeLT_succ _ _).mp qd⟩,?_⟩
    funext i
    change ((i:K)-a)*z (i:K)*Q.eval (i:K)=1*(primitive (anchoredGridInput M z (p:K[X]))).eval (i:K)
    rw [one_mul]
    exact (reads (i:K) i.property).symm
  have inj : Function.Injective I := anchored_grid_primitive_read_injective M five x0 z s S ins room support
  have same : I.range=O.range := Submodule.eq_of_le_of_finrank_le included
    ((LinearMap.finrank_range_le O).trans_eq (LinearMap.finrank_range_of_inj inj).symm)
  intro P pd
  let p : N := ⟨P,(natDegree_le_iff_mem_degreeLT_succ _ _).mp pd⟩
  have target : O p∈O.range := ⟨p,rfl⟩
  rw [←same] at target
  obtain ⟨q,eq⟩ := target
  refine ⟨(q:K[X]),(natDegree_le_iff_mem_degreeLT_succ _ _).mpr q.property,fun x hx=>?_⟩
  have reads := congrFun eq ⟨x,hx⟩
  change 1*(primitive (anchoredGridInput M z (q:K[X]))).eval x=(x-a)*z x*P.eval x at reads
  simpa only [one_mul] using reads

/-- Actual paid forward data yield a true anchored derivative
family, with all inverse read calculations through the verified
five-grid interpolation of the ordinary primitive. -/
theorem anchored_grid_forward_gives_derivative_family
    (M : Finset K) (five : M.card=5) (x0 : ∀ x∈M,x≠0)
    (z : K→K) (a : K) (s : ℕ) (S : Finset K) (ins : S⊆M) (room : s<S.card)
    (support : ∀ x∈S,z x≠0)
    (forward : ∀ P : K[X],P.natDegree≤s → ∃ Q : K[X],Q.natDegree≤s ∧
      ∀ x∈M,(primitive (anchoredGridInput M z P)).eval x=(x-a)*z x*Q.eval x) :
    Nonempty (AnchoredDerivativeFamily M a z s) := by
  have onto := anchored_grid_inclusion_pays_every_target M five x0 z a s S ins room support forward
  let U (P : K[X]) := Lagrange.interpolate M id (fun x=>(x-a)*z x*P.eval x/x^2)
  let Q (P : K[X]) : K[X] := if pd : P.natDegree≤s then Classical.choose (onto P pd) else 0
  have interp (P : K[X]) (x : K) (hx : x∈M) : (U P).eval x=(x-a)*z x*P.eval x/x^2 :=
    Lagrange.eval_interpolate_at_node (s:=M) (v:=id) (fun x : K=>(x-a)*z x*P.eval x/x^2)
      (Set.injOn_id (M:Set K)) hx
  have choice (P : K[X]) (pd : P.natDegree≤s) :
      (Q P).natDegree≤s ∧
      ∀ x∈M,(primitive (anchoredGridInput M z (Q P))).eval x=(x-a)*z x*P.eval x := by
    simpa only [Q,dif_pos pd] using Classical.choose_spec (onto P pd)
  refine ⟨⟨U,Q,?_,fun P pd=>(choice P pd).1,?_,?_⟩⟩
  · intro P _
    by_cases pz : U P=0
    · simp [pz]
    · have d := Lagrange.degree_interpolate_lt (s:=M) (v:=id)
        (fun x : K=>(x-a)*z x*P.eval x/x^2) (Set.injOn_id (M:Set K))
      change (U P).degree<(M.card:WithBot ℕ) at d
      have dd := (natDegree_lt_iff_degree_lt pz).mpr d
      omega
  · intro P _ x hx
    rw [interp P x hx]
    rw [mul_comm]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (x0 x hx))
  · intro P pd x hx
    have inverse := reviewed_primitive_five_grid_inverse M five x0 (anchoredGridInput M z (Q P))
      (anchored_grid_input_degree M five _ _) (anchored_grid_input_zero _ _ _)
      (fun x=>(x-a)*z x*P.eval x) (choice P pd).2
    change (((X:K[X])^2*U P).derivative).eval x=z x*(Q P).eval x
    rw [inverse]
    exact anchored_grid_input_val M z _ hx (x0 x hx)

#print axioms anchored_grid_inclusion_pays_every_target
#print axioms anchored_grid_forward_gives_derivative_family
end
end RKResearch.Certified.Graded.ERK12
end
