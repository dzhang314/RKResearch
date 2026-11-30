module
public import ERK12WidthEighteenSixSlice
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Actual sharp bY^j primitive relation in a denominator-cleared
form. Its residual multiplier has degree strictly less than j.
The protected physical penultimate value is fixed independently
of any live/raw choices on the other four exterior rows. -/
theorem actual_sharp_newton_b_adjoints
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (j : ℕ) (positive : 1≤j) (paid : j≤4) :
    ∃ P : K[X], P.degree<(j:WithBot ℕ) ∧
      ((j+1:ℕ):K) • mat A.transpose (reflectedStageWeight A b j)=
        reflectedStageWeight A b (j+1)+weightedEval (reflectedClock A) (quadraticSeed A b) P ∧
      P.eval (reflectedClock A penultimate18)=(reflectedClock A penultimate18)^(j-1) := by
  obtain ⟨_,_,_,_,measured,_,_⟩ := exists_actual_great_six_terminal strict ho f6
  obtain ⟨band,_,_⟩ := actual_sharp_reverse_h_band strict ho f6
  have raw := adjointFlag_credit (A:=A) (b:=b) (monomialCredit A b) (j-1)
    (monomial_mem_credit (A:=A) (b:=b) (j-1) j (by omega))
  have old : reflectedStageRow A b j∈back A b j := by
    change reflectedStageRow A b j∈primitiveBack A b (j-1+1) at raw
    rw [show j-1+1=j by omega] at raw
    rw [(measured.flagExact j paid).1]
    exact raw
  rw [band j paid] at old
  obtain ⟨P,deg,equ⟩ := mem_weightedBand.mp old
  have law : ((j+1:ℕ):K) • mat A.transpose (reflectedStageWeight A b j)=
      reflectedStageWeight A b (j+1)+weightedEval (reflectedClock A) (quadraticSeed A b) P := by
    have e := congrArg (fun w : Fin 18→K=>w+reflectedStageWeight A b (j+1)) equ
    rw [reflectedStageRow,sub_add_cancel,add_comm] at e
    exact e.symm
  refine ⟨P,deg,law,?_⟩
  let t := reflectedClock A penultimate18
  have prot := actual_sharp_protected_successors_native strict ho f6
  have tne : t≠0 := by
    intro z
    exact prot.penOffUnit (sub_eq_zero.mp z).symm
  have endY : reflectedClock A (Fin.last 17)=0 := by
    change (1:K)-nodes A (Fin.last 17)=0
    rw [prot.lastUnit,sub_self]
  have endWeight : reflectedStageWeight A b j (Fin.last 17)=0 := by
    simp only [reflectedStageWeight,endY,zero_pow (by omega : j≠0),mul_zero]
  have axis := congrFun law penultimate18
  simp only [Pi.smul_apply,smul_eq_mul,mat_transpose_penultimate strict,endWeight,mul_zero,
    Pi.add_apply,weightedEval_apply,prot.penH] at axis
  change 0=b penultimate18*t^(j+1)+P.eval t*(-(b penultimate18*t^2)) at axis
  rw [show j+1=(j-1)+2 by omega,pow_add] at axis
  have result : (b penultimate18*t^2)*(t^(j-1)-P.eval t)=0 := by
    linear_combination -axis
  exact (sub_eq_zero.mp ((mul_eq_zero.mp result).resolve_left
    (mul_ne_zero prot.penLive (pow_ne_zero _ tne)))).symm

/-- Actual sharp hY^k advance belongs to the next backward band,
with its actual protected penultimate root. No leading coefficient
or extra normalized primitive pivot is assumed yet. -/
theorem actual_sharp_newton_h_adjoints
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (k : ℕ) (paid : k≤2) :
    ∃ L : K[X],L.degree<((k+2:ℕ):WithBot ℕ) ∧
      mat A.transpose (reflectedHMark A b k)=
        weightedEval (reflectedClock A) (quadraticSeed A b) L ∧
      L.eval (reflectedClock A penultimate18)=0 := by
  obtain ⟨band,_,_⟩ := actual_sharp_reverse_h_band strict ho f6
  have paid0 := actual_sharp_hMark_back strict ho f6 (k+1) k (by omega) (by omega)
  have adv := adjointFlag_transpose (A:=A) (b:=b) (pairCredit A b) (k+1)
    (Submodule.mem_map_of_mem paid0)
  change mat A.transpose (reflectedHMark A b k)∈back A b (k+2) at adv
  rw [band (k+2) (by omega)] at adv
  obtain ⟨L,deg,eq⟩ := mem_weightedBand.mp adv
  refine ⟨L,deg,eq.symm,?_⟩
  have prot := actual_sharp_protected_successors_native strict ho f6
  have read := congrFun eq penultimate18
  rw [weightedEval_apply,mat_transpose_penultimate strict,reflectedHMark_at,prot.lastH,
    mul_zero,mul_zero] at read
  exact (mul_eq_zero.mp read).resolve_right prot.penHLive

#print axioms actual_sharp_newton_b_adjoints
#print axioms actual_sharp_newton_h_adjoints

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
