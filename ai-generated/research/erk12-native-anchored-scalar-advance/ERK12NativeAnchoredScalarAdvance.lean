module
public import ERK12NativeAnchoredGridPrimitive
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- True anchored degree-five interpolant of weighted polynomial
values on five nonzero scalar model labels. -/
def anchoredGridInput (M : Finset K) (z : K→K) : K[X] →ₗ[K] K[X] :=
  (LinearMap.mulLeft K (X:K[X])).comp ((Lagrange.interpolate M id).comp
    (LinearMap.pi fun x : K=> (z x/x) • Polynomial.leval x))

theorem anchored_grid_input_val (M : Finset K) (z : K→K) (P : K[X]) {x : K}
    (hx : x∈M) (x0 : x≠0) : (anchoredGridInput M z P).eval x=z x*P.eval x := by
  change (X*Lagrange.interpolate M id (fun a=>z a/a*P.eval a)).eval x=_
  have e := Lagrange.eval_interpolate_at_node (s:=M) (v:=id)
    (fun a : K=>z a/a*P.eval a) (Set.injOn_id (M:Set K)) hx
  change (Lagrange.interpolate M id (fun a=>z a/a*P.eval a)).eval x=_
    at e
  rw [eval_mul,eval_X,e]
  field_simp [x0]

theorem anchored_grid_input_zero (M : Finset K) (z : K→K) (P : K[X]) :
    (anchoredGridInput M z P).eval 0=0 := by
  change (X*Lagrange.interpolate M id (fun a=>z a/a*P.eval a)).eval 0=0
  rw [eval_mul,eval_X,zero_mul]

theorem anchored_grid_input_degree (M : Finset K) (five : M.card=5)
    (z : K→K) (P : K[X]) : (anchoredGridInput M z P).natDegree≤5 := by
  let p := Lagrange.interpolate M id (fun a=>z a/a*P.eval a)
  change (X*p).natDegree≤5
  have d : p.natDegree≤4 := by
    by_cases p0 : p=0
    · simp [p0]
    · have hh := Lagrange.degree_interpolate_lt (s:=M) (v:=id)
        (fun a : K=>z a/a*P.eval a) (Set.injOn_id (M:Set K))
      change p.degree<(M.card:WithBot ℕ) at hh
      have dd := (natDegree_lt_iff_degree_lt p0).mpr hh
      omega
  exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)

theorem natDegree_le_iff_mem_degreeLT_succ (P : K[X]) (s : ℕ) :
    P.natDegree≤s ↔ P∈degreeLT K (s+1) := by
  rw [degreeLT_succ_eq_degreeLE,mem_degreeLE,natDegree_le_iff_degree_le]

/-- Model evaluation as a genuine linear map. Heads and later
marks are held as scalar weights, never substituted into A. -/
def weightedGridValues (M : Finset K) (z : K→K) : K[X] →ₗ[K] (M→K) :=
  LinearMap.pi fun x : M=> z x • Polynomial.leval (x:K)

@[simp] theorem weighted_grid_values_at (M : Finset K) (z : K→K) (P : K[X]) (x : M) :
    weightedGridValues M z P x=z (x:K)*P.eval (x:K) := rfl

variable [CharZero K]

/-- The actual anchored primitive value map is injective when
the input head has support at strictly more than s model labels.
This allows exactly one missing model in the degree-two case. -/
theorem anchored_grid_primitive_read_injective
    (M : Finset K) (five : M.card=5) (x0 : ∀ x∈M,x≠0)
    (z : K→K) (s : ℕ) (S : Finset K) (ins : S⊆M) (room : s<S.card)
    (support : ∀ x∈S,z x≠0) :
    Function.Injective (((weightedGridValues M fun _=>1).comp (primitive.comp
      (anchoredGridInput M z))).comp (degreeLT K (s+1)).subtype) := by
  intro p q eq
  let f := anchoredGridInput M z (p:K[X])
  let g := anchoredGridInput M z (q:K[X])
  have agreement (x : K) (hx : x∈M) : (primitive f).eval x=(primitive g).eval x := by
    have e := congrFun eq ⟨x,hx⟩
    change (1:K)*(primitive f).eval x=1*(primitive g).eval x at e
    simpa only [one_mul] using e
  have ff := reviewed_primitive_five_grid_inverse M five x0 f (anchored_grid_input_degree M five _ _)
    (anchored_grid_input_zero _ _ _) (fun x=>(primitive f).eval x) (fun _ _=>rfl)
  have gg := reviewed_primitive_five_grid_inverse M five x0 g (anchored_grid_input_degree M five _ _)
    (anchored_grid_input_zero _ _ _) (fun x=>(primitive f).eval x) (fun x hx=>(agreement x hx).symm)
  have fg : f=g := ff.symm.trans gg
  have pd : (p:K[X]).natDegree≤s := (natDegree_le_iff_mem_degreeLT_succ _ _).mpr p.property
  have qd : (q:K[X]).natDegree≤s := (natDegree_le_iff_mem_degreeLT_succ _ _).mpr q.property
  apply Subtype.ext
  apply equal_poly_of_natDegree_lt_finite_grid S (pd.trans_lt room) (qd.trans_lt room)
  intro x hx
  have xm := ins hx
  have e := congrArg (fun P : K[X]=>P.eval x) fg
  change (anchoredGridInput M z (p:K[X])).eval x=(anchoredGridInput M z (q:K[X])).eval x at e
  rw [anchored_grid_input_val M z _ xm (x0 x xm),anchored_grid_input_val M z _ xm (x0 x xm)] at e
  exact mul_left_cancel₀ (support x hx) e

#print axioms anchored_grid_input_val
#print axioms anchored_grid_primitive_read_injective
end
end RKResearch.Certified.Graded.ERK12
end
