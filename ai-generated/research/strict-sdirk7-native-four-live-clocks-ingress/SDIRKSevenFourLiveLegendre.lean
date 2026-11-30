module
public import SDIRKSevenActualSingularSquare
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded Polynomial
open scoped Matrix BigOperators Polynomial

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K}

def scaledLegendre3 (z x : K) : K := 20*x^3-30*z*x^2+12*z^2*x-z^3
def scaledLegendre4 (z x : K) : K := 70*x^4-140*z*x^3+90*z^2*x^2-20*z^3*x+z^4

private theorem coeff_paid_on_actual_live_roots
    (ho : HasOrder 7 A b) {p : K[X]} (degree : p.natDegree≤4)
    (van : ∀ i : Fin 8,b i≠0 → p.eval (nodes A i)=0) (j : Nat) (hj : j≤2) :
    (∑ k : Fin 5,p.coeff k.val/((k.val+j+1:Nat):K))=0 := by
  have mom (k : Fin 5) :
      (∑ i : Fin 8,b i*(nodes A i)^(k.val+j))=
        1/((k.val+j+1:Nat):K) := by
    simpa only [Nat.cast_add,Nat.cast_one] using clock_moments_eight ho (k.val+j) (by omega)
  have eval (x : K) : p.eval x=∑ k : Fin 5,p.coeff k.val*x^k.val := by
    let f (k : Nat) := p.coeff k*x^k
    change p.eval x=∑ k : Fin 5,f k.val
    rw [Fin.sum_univ_eq_sum_range f 5]
    exact eval_eq_sum_range' (by omega : p.natDegree<5) x
  have q : (∑ i : Fin 8,b i*(nodes A i)^j*p.eval (nodes A i))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : b i=0
    · rw [h,zero_mul,zero_mul]
    · rw [van i h,mul_zero]
  rw [←q]
  simp_rw [eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  -- The ordinary moment is provided on the whole chronological bank.
  have e : p.coeff k.val/((k.val+j+1:Nat):K)=
      p.coeff k.val*(∑ i : Fin 8,b i*(nodes A i)^(k.val+j)) := by rw [mom]; ring
  rw [e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ring

private theorem orthogonal_quartic_eval (p : K[X]) (degree : p.natDegree≤4)
    (paid : ∀ j : Nat,j≤2 → (∑ k : Fin 5,p.coeff k.val/((k.val+j+1:Nat):K))=0) :
    let α := (p.coeff 3+2*p.coeff 4)/20
    let β := p.coeff 4/70
    ∀ x : K,p.eval x=α*scaledLegendre3 1 x+β*scaledLegendre4 1 x := by
  intro α β x
  have q0 := paid 0 (by decide)
  have q1 := paid 1 (by decide)
  have q2 := paid 2 (by decide)
  norm_num [Fin.sum_univ_succ] at q0 q1 q2
  have h₀ : p.coeff 0= -α+β := by dsimp [α,β]; linear_combination 9*q0-36*q1+30*q2
  have h₁ : p.coeff 1=12*α-20*β := by dsimp [α,β]; linear_combination (-36)*q0+192*q1-180*q2
  have h₂ : p.coeff 2= -30*α+90*β := by dsimp [α,β]; linear_combination 30*q0-180*q1+180*q2
  let f (k : Nat) := p.coeff k*x^k
  have ek : p.eval x=∑ k : Fin 5,f k.val := by
    rw [Fin.sum_univ_eq_sum_range f 5]
    exact eval_eq_sum_range' (by omega : p.natDegree<5) x
  rw [ek]
  norm_num [Fin.sum_univ_succ,f]
  rw [h₀,h₁,h₂]
  dsimp [α,β,scaledLegendre3,scaledLegendre4]
  ring

/-- With at most four actual live clock labels, the literal monic
support polynomial must be a nonzero pair of paid Legendre columns.
No assumption is made about label multiplicities or sign of weights. -/
theorem actual_at_most_four_live_clock_legendre (ho : HasOrder 7 A b) {T : Finset K}
    (cap : T.card≤4) (seen : ∀ i : Fin 8,b i≠0 → nodes A i∈T) (z : K) (nz : z≠0) :
    ∃ α β : K, (α≠0 ∨ β≠0) ∧ ∀ i : Fin 8,b i≠0 →
      α*scaledLegendre3 z (clock z A i)+β*scaledLegendre4 z (clock z A i)=0 := by
  let p : K[X] := ∏ t ∈ T,(X-C t)
  have bounded : p.natDegree≤4 := by
    dsimp [p]
    rw [Polynomial.natDegree_prod_of_monic T _ (fun i _=>monic_X_sub_C i)]
    simpa using cap
  have monic : p.Monic := monic_prod_of_monic T _ (fun i _=>monic_X_sub_C i)
  have hvan (i : Fin 8) (hi : b i≠0) : p.eval (nodes A i)=0 := by
    dsimp [p]
    simp only [eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (seen i hi) (sub_self _)
  have paid := coeff_paid_on_actual_live_roots ho bounded hvan
  let α := (p.coeff 3+2*p.coeff 4)/20
  let β := p.coeff 4/70
  have model (x : K) : p.eval x=α*scaledLegendre3 1 x+β*scaledLegendre4 1 x :=
    orthogonal_quartic_eval p bounded paid x
  have ne : α≠0 ∨ β≠0 := by
    by_contra e
    have na : α=0 := by by_contra h; exact e (Or.inl h)
    have nb : β=0 := by by_contra h; exact e (Or.inr h)
    have hp0 (x : K) : p.eval x=0 := by rw [model,na,nb,zero_mul,zero_mul,add_zero]
    haveI : Infinite K := Infinite.of_injective (fun n : Nat=>(n:K)) Nat.cast_injective
    have z0 : p=0 := Polynomial.funext (fun x=>by simpa using hp0 x)
    exact monic.ne_zero z0
  refine ⟨z*α,β,ne.imp (mul_ne_zero nz) id,fun i hi=>?_⟩
  have qi := (model (nodes A i)).symm.trans (hvan i hi)
  have clockh : clock z A i=z*nodes A i := congrFun (clock_scale z A) i
  rw [clockh]
  unfold scaledLegendre3 scaledLegendre4 at *
  linear_combination z^4*qi

#print axioms actual_at_most_four_live_clock_legendre
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
