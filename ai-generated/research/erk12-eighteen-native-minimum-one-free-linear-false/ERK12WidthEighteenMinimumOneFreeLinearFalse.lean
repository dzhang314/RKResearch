module
public import ERK12WidthEighteenMinimumLiteralResidualShift
public import ERK12NativeOneFreeLinearForwardLowDegree

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- The earlier quadratic-budget chart with one free common root
cannot pay a literal affine residual step. The direct low-degree
poles certify the scalar contradiction without a Taylor import. -/
theorem actual_minimum_one_free_linear_residual_false (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {i o : Fin 18} (i12 : i.val≤12) (o12 : o.val≤12)
    (step : o.val ≤ i.val+1) {a γ : ℝ}
    (one : P.shared \ minimumLiteralOpeningLabels M P.shared i.val={γ})
    (fresh : a∉minimumLiteralResidualLabels M P.shared i.val)
    (shape : minimumLiteralResidualLabels M P.shared o.val=insert a
      (minimumLiteralResidualLabels M P.shared i.val))
    (same : minimumLiteralOpeningLabels M P.shared o.val=minimumLiteralOpeningLabels M P.shared i.val)
    (budget : (minimumLiteralResidualLabels M P.shared i.val).card+1+P.shared.card=6) :
    False := by
  have live : γ∈P.shared \ minimumLiteralOpeningLabels M P.shared i.val := by
    rw [one]
    exact Finset.mem_singleton_self _
  have gm := P.sharedSubset (Finset.mem_sdiff.mp live).1
  have full := actual_minimum_free_residual_weight_full P strict prot Head marker gU rel flags
    ⟨γ,live⟩
  let Z (x : ℝ) := if x=γ then 0 else minimumResidualWeight P i.val x
  have zz : Z γ=0 := by simp [Z]
  have apart (x : ℝ) (gx : x≠γ) : Z x=minimumResidualWeight P i.val x := ite_eq_right gx
  apply fixed_one_free_linear_forward_low_degree_false P.grid P.five (fun x xm=>(P.roots x).mp xm)
    (a:=a) gm Z zz (fun x xm gx=>by rw [apart x gx]; exact full x xm)
  intro f p fd f0 pd fRead
  obtain ⟨R,Rd,out⟩ := actual_minimum_literal_residual_shift P strict last prot Head w4 flags
    zeroLoud qDegree i12 o12 step fresh shape same budget f p fd f0 pd (fun x xm own=>by
      rw [one,Finset.mem_singleton] at own
      simpa only [apart x own] using fRead x xm own)
  exact ⟨R,Rd,fun x xm own=>by
    rw [apart x own]
    exact out x xm (by rw [one,Finset.mem_singleton]; exact own)⟩

#print axioms actual_minimum_one_free_linear_residual_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
