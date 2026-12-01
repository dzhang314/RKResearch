module
public import ERK12WidthEighteenMinimumNormalizedPaidAdvance
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- The paid model weight after removing only the literal residual
event labels. A common opening alone does not insert a factor. -/
def minimumResidualWeight (P : MinimumCommonNormalizedModel M w Q) (n : ℕ) (x : ℝ) : ℝ :=
  minimumCommonCalibratedWeight P x*(finiteClockFactors (minimumLiteralResidualLabels M P.shared n)).eval x

theorem minimum_residual_weight_ne_iff (P : MinimumCommonNormalizedModel M w Q) (n : ℕ)
    {x : ℝ} (xm : x∈P.grid) :
    minimumResidualWeight P n x≠0 ↔ x∉minimumLiteralResidualLabels M P.shared n := by
  constructor
  · intro h hit
    exact h (by rw [minimumResidualWeight,finite_clock_factors_eval_zero _ hit,mul_zero])
  · intro h
    exact mul_ne_zero (minimum_common_calibrated_weight_nonzero P xm)
      (finite_clock_factors_eval_nonzero _ h)

theorem minimum_residual_weight_after_insert (P : MinimumCommonNormalizedModel M w Q)
    {i o : ℕ} {a : ℝ} (fresh : a∉minimumLiteralResidualLabels M P.shared i)
    (e : minimumLiteralResidualLabels M P.shared o=insert a (minimumLiteralResidualLabels M P.shared i)) :
    minimumResidualWeight P o=fun x=>(x-a)*minimumResidualWeight P i x := by
  funext x
  rw [minimumResidualWeight,e,finite_clock_factors_insert _ fresh,eval_mul,eval_sub,eval_X,eval_C,
    minimumResidualWeight]
  ring

/-- A grade-five anchored flag pays its original next grade-six
primitive, at exact dimensions determined by the literal residual
set and number of shared roots; assignments at still free common
axes are not imposed. -/
theorem actual_minimum_normalized_scalar_transition (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {i o : Fin 18} (i12 : i.val≤12) (o12 : o.val≤12)
    (step : o.val ≤ i.val+1) {s k : ℕ}
    (inDegree : (minimumLiteralResidualLabels M P.shared i.val).card+s+P.shared.card=6)
    (outDegree : (minimumLiteralResidualLabels M P.shared o.val).card+k+P.shared.card=7)
    (f p : ℝ[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0) (pd : p.natDegree≤s)
    (fits : ∀ x∈P.grid,x∉P.shared \ minimumLiteralOpeningLabels M P.shared i.val →
      f.eval x=minimumResidualWeight P i.val x*p.eval x) :
    ∃ T : ℝ[X],T.natDegree≤k ∧
      ∀ x∈P.grid,x∉P.shared \ minimumLiteralOpeningLabels M P.shared o.val →
        (primitive f).eval x=minimumResidualWeight P o.val x*T.eval x := by
  let B := minimumLiteralResidualLabels M P.shared
  let W := minimumCommonCalibratedWeight P
  let N := finiteClockFactors (B i.val)*p
  have nd : N.natDegree+P.shared.card≤6 := by
    have deg := natDegree_mul_le (p:=finiteClockFactors (B i.val)) (q:=p)
    rw [finite_clock_factors_degree] at deg
    change N.natDegree≤(B i.val).card+p.natDegree at deg
    change (B i.val).card+s+P.shared.card=6 at inDegree
    omega
  have holes (x : ℝ) (xB : x∈B i.val) : N.eval x=0 := by
    simp only [N,eval_mul,finite_clock_factors_eval_zero _ xB,zero_mul]
  have model (x : ℝ) (xm : x∈P.grid)
      (active : x∉P.shared \ minimumLiteralOpeningLabels M P.shared i.val) :
      f.eval x=W x*N.eval x := by
    rw [fits x xm active]
    simp only [W,N,B,minimumResidualWeight,eval_mul,mul_assoc]
  obtain ⟨R,Rd,van,read⟩ := actual_minimum_normalized_paid_advance P strict last prot Head w4
    flags zeroLoud qDegree i12 o12 step f N fd f0 nd holes model
  have bound : R.natDegree ≤ (B o.val).card+k := by
    change (B o.val).card+k+P.shared.card=7 at outDegree
    omega
  obtain ⟨T,Td,rep⟩ := finite_clock_factors_divide_paid_polynomial (B o.val) R
    (s:=k) bound van
  refine ⟨T,Td,fun x xm active=>?_⟩
  rw [read x xm active,rep,eval_mul,←mul_assoc] <;> rfl

#print axioms minimum_residual_weight_after_insert
#print axioms actual_minimum_normalized_scalar_transition

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
