module

public import ERK12WidthEighteenCyclicFlag

@[expose] public section

/-! # Genuine cyclic scalar traces in grades two through four -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint RKCert.OneEscape
open RKCert.Endpoint.WeightedClock
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Each actual numerical vector of grade two, three or four is
a polynomial of the same degree on the individual physical
first-residual-active coordinates. No active-clock distinctness is
required. The bound refers to the ordinary, not reflected, clock. -/
theorem actual_minimum_cyclic_graded_active_scalar_trace
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {j : ℕ} (lo : 2≤j) (hi : j≤4)
    {v : Fin 18→K} (inJ : v∈treeSpace A j) :
    ∃ P : K[X], P.natDegree≤j ∧
      ∀ i,firstSeed A b i≠0 → v i=P.eval (nodes A i) := by
  let g := firstSeed A b
  have paid : g*v∈annih (treeSpace A (10-j)) := by
    apply mem_annih.mpr
    intro u hu
    have w := treeSpace_mul inJ hu
    rw [show j+(10-j)=10 by omega] at w
    have z := mem_annih.mp (reflectedStageRow_annih ho 10 0 (by decide)) _ w
    change row g (v*u)=0 at z
    simpa only [row_apply,dotProduct,Pi.mul_apply,mul_assoc] using z
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have B : back A b j=annih (treeSpace A (10-j)) := by
    obtain rfl|rfl|rfl : j=2 ∨ j=3 ∨ j=4 := by omega
    · exact T.backTwo
    · exact T.backThree
    · exact T.measured.backFull
  have F := (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).1
  rw [←B,F j hi] at paid
  obtain ⟨P,pd,read⟩ := mem_weightedBand.mp paid
  have d : P.natDegree≤j := by
    by_cases p0 : P=0
    · simp [p0]
    · have z := (natDegree_lt_iff_degree_lt p0).mpr pd
      omega
  have reflectDegree : (1-X : K[X]).natDegree=1 := by
    have eq : (1-X : K[X])=-(X-Polynomial.C (1:K)) := by simp [neg_sub]
    rw [eq,natDegree_neg,natDegree_X_sub_C]
  refine ⟨P.comp (1-X),natDegree_comp_le.trans (by rw [reflectDegree,mul_one]; exact d),?_⟩
  intro i nz
  have e := congrFun read i
  simp only [weightedEval_apply,Pi.mul_apply] at e
  have eq : v i=P.eval (reflectedClock A i) := by
    apply mul_right_cancel₀ nz
    calc
      v i*g i=g i*v i := mul_comm _ _
      _=P.eval (reflectedClock A i)*g i := e.symm
  simpa only [eval_comp,eval_sub,eval_one,eval_X,reflectedClock,Pi.sub_apply,Pi.one_apply]
    using eq

#print axioms actual_minimum_cyclic_graded_active_scalar_trace

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
