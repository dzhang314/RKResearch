module
public import ERK12WidthEighteenMinimumCommonLiteralTies

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- An unbegun actual common root excludes every physically earlier
zero-head model contact. This is the exact local source of the
no-missing-model-with-free-axis rule; the output tests the chosen
original row, not just a live label somewhere later in the prefix. -/
theorem minimum_common_opening_precedes_zero_head_model
    (strict : ∀ i j,i≤j→A i j=0)
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q)
    {a z : ℝ} (ar : originalLobattoClockD a=0)
    (tie : MinimumCommonLiteralTie M w Q a z)
    {j : Fin 18} (jR : j∈minimumEightPrefixRows M)
    (jroot : originalLobattoClockD (nodes A j)=0) (jw : w j=0) :
    tie.row < j := by
  by_contra notAfter
  have je : j ≤ tie.row := le_of_not_gt notAfter
  have ext := (minimum_eight_prefix_rows_actual M).2 j jR
  have j12 := ext.1
  let out : Fin 18 := ⟨j.val+1,by omega⟩
  have enters : j < out := Nat.lt_succ_self _
  obtain ⟨P,_,trace⟩ := actual_minimum_common_cardinal_prefix_trace strict prot Head M
    marker gU rel ar tie.companionDegree tie.companionEquation
    (inputStop:=j) (outputStop:=out) j12.le (by exact le_rfl)
    (fun k pre outside eq=>(tie.first k (pre.trans_le je) outside eq).elim)
  have zero := trace j enters ext.2.2
  rw [jw,mul_zero] at zero
  exact cardinal_input_primitive_nonzero a (nodes A j) ar jroot zero

/-- An ordinary fixed clock, or the living completion of a common
clock, cannot spend its residual event while any common root still
has not reached its actual first row. This formulation does not
require a choice of numeric label ordering or roots labeled by
continuity boxes. -/
theorem minimum_common_free_excludes_fixed_residual
    (strict : ∀ i j,i≤j→A i j=0)
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    {a z : ℝ} (ar : originalLobattoClockD a=0)
    (tie : MinimumCommonLiteralTie M w Q a z) {n : ℕ} (free : n ≤ tie.row.val)
    {j : Fin 18} (jR : j∈minimumEightPrefixRows M) (early : j.val<n)
    (jroot : originalLobattoClockD (nodes A j)=0)
    (residue : Q.eval (nodes A j)≠0 ∨ w j=0) :
    False := by
  have jw : w j=0 := by
    rcases residue with q|z
    · have p := flags.scalar j jR
      rw [jroot,mul_zero] at p
      exact (mul_eq_zero.mp p.symm).resolve_left q
    · exact z
  have atFirst := minimum_common_opening_precedes_zero_head_model strict prot Head M
    marker gU rel ar tie jR jroot jw
  have wrong : tie.row.val < j.val := atFirst
  omega

#print axioms minimum_common_opening_precedes_zero_head_model
#print axioms minimum_common_free_excludes_fixed_residual

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
