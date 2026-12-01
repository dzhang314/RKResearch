module
public import ERK12WidthEighteenSharpSpreadWeightedBand
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Multiply the actual coordinatewise weighted identity by
the original value before summing a single fibre. This accounts
for raw peers without any signed division or raw-row removal. -/
theorem masked_weighted_row_of_fibre_identity {s : ℕ}
    {y b h v u : Fin s→K} {x m : K}
    (eq : ∀ i,y i=x → b i*u i=m*h i) :
    row (clockPart y x (diag b v)) u=m*clockCharge h y v x := by
  simp only [clockCharge,row_apply,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases atX : y i=x
  · simp only [clockPart,ite_eq_left atX,diag_apply]
    calc
      b i*v i*u i=(b i*u i)*v i := by ac_rfl
      _ = m*(h i*v i) := by rw [eq i atX,mul_assoc]
  · simp only [clockPart,ite_eq_right atX,zero_mul,mul_zero]

variable [CharZero K]

/-- If the ordinary and quadratic-adjoint pools of an arbitrary
physical column both vanish separately, each localization of
its true weighted column annihilates the rank-13 numerical base.
No head representation or purity premise on that input is needed. -/
theorem actual_sharp_pool_weighted_local_annihilator
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v : Fin 18 → K} (bZero : ∀ x,clockCharge b (reflectedClock A) v x=0)
    (hZero : ∀ x,clockCharge (quadraticSeed A b) (reflectedClock A) v x=0)
    (x : K) :
    clockPart (reflectedClock A) x (diag b v) ∈ annih (sharpNumericalBase A) := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let l := clockPart y x (diag b v)
  apply mem_annih.mpr
  intro e eB
  obtain ⟨u,⟨a,rfl⟩,w,wS,rfl⟩ := Submodule.mem_sup.mp eB
  have part1 : row l (coeffEval A 6 a)=0 := by
    by_cases some : ∃ (i : Fin 18),y i=x
    · obtain ⟨i,cx⟩ := some
      have id (j : Fin 18) (atX : y j=x) : b j*coeffEval A 6 a j=coeffEval A 6 a i*b j := by
        have same := atX.trans cx.symm
        change (1:K)-nodes A j=1-nodes A i at same
        have c : nodes A j=nodes A i := by linear_combination -same
        simp only [coeffEval_apply,normTree_clockTree,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c]
        exact mul_comm _ _
      change row (clockPart y x (diag b v)) (coeffEval A 6 a)=0
      rw [masked_weighted_row_of_fibre_identity id,bZero x,mul_zero]
    · have no : l=0 := by
        funext i
        have ni : y i ≠ x := fun e=>some ⟨i,e⟩
        simp [l,clockPart,ni]
      rw [no]
      simp only [row_apply,dotProduct,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  have part2 : row l w=0 := by
    obtain ⟨P,_,rep⟩ := mem_weightedBand.mp
      (actual_sharp_weighted_spread_in_band strict ho f6 (Submodule.mem_map_of_mem wS))
    have id (i : Fin 18) (atX : y i=x) : b i*w i=P.eval x*h i := by
      have e := congrFun rep i
      rw [weightedEval_apply,diag_apply] at e
      change P.eval (y i)*h i=b i*w i at e
      rw [atX] at e
      exact e.symm
    change row (clockPart y x (diag b v)) w=0
    rw [masked_weighted_row_of_fibre_identity id,hZero x,mul_zero]
  change row l (coeffEval A 6 a+w)=0
  rw [map_add,part1,part2,zero_add]

#print axioms masked_weighted_row_of_fibre_identity
#print axioms actual_sharp_pool_weighted_local_annihilator
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
