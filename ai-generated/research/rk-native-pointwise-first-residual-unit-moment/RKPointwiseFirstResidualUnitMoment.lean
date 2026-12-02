module

public import RKPaidBackwardModelPairing
public import RKCert.ReviewedNative.ReverseFlag

@[expose] public section

/-! # A unit moment from an exact original pointwise residual fit -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch Polynomial

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- An ordinary polynomial fit and a first-residual polynomial fit
with the same individual original weighted values have an exact
zero unit moment at their separately affordable degrees. This
uses ordinary order only, not a clock count or sign. -/
theorem unit_moment_zero_of_pointwise_first_residual
    {ι : Type*} [Fintype ι] {A : Matrix ι ι K} {b : ι→K} {p : ℕ}
    (ho : HasOrder p A b) {P H : K[X]} (pP : P.natDegree+1≤p) (pH : H.natDegree+2≤p)
    (pointwise : ∀ i,b i*P.eval (nodes A i)=reflectedStageRow A b 0 i*H.eval (nodes A i)) :
    formalUnitMoment P=0 := by
  have ordinary : row b (evalNodes A P)=formalUnitMoment P := by
    have h := probe_evalNodes ho P 0 (by omega)
    simpa only [probe,pow_zero,one_mul,mul_one,formalUnitMoment] using h
  have residual : row (reflectedStageRow A b 0) (evalNodes A H)=0 :=
    LinearMap.mem_ker.mp (reflectedStageRow_treeSpace ho H.natDegree 0 (by omega)
      (evalNodes_mem_treeSpace A H le_rfl))
  have both : row b (evalNodes A P)=row (reflectedStageRow A b 0) (evalNodes A H) := by
    simp only [row_apply,dotProduct,evalNodes_apply]
    exact Finset.sum_congr rfl (fun i _=>pointwise i)
  exact ordinary.symm.trans (both.trans residual)

#print axioms unit_moment_zero_of_pointwise_first_residual

end
end RKResearch.Certified.Graded.Reverse
