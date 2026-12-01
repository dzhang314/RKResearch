module
public import ERK12WidthEighteenMinimumCommonFibreMarks
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The actual opening at a true common root, with its paid
reciprocal head and the exact chronology of both physical events. -/
structure MinimumCommonLiteralTie
    {t : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)} (M : MinimumThreeUnitPlacedMasks A b t U)
    (w : Fin 18→ℝ) (Q : ℝ[X]) (a z : ℝ) where
  row : Fin 18
  exterior : row∈minimumEightPrefixRows M
  own : nodes A row=a
  raw : b row=0
  loud : w row≠0
  calibrated : z*w row=1
  first : ∀ j : Fin 18,j < row → ¬live U j → nodes A j≠a
  later : ∀ j∈minimumEightPrefixRows M,row < j → nodes A j=a → b j≠0 ∧ w j=0
  companion : ℝ[X]
  companionDegree : companion.degree < (2:WithBot ℕ)
  companionEquation : (X-C a)*companion= -(C ((132:ℝ)^3)*Q)
  transverseRead : (cardinalInput a).eval a+companion.eval a*w row≠0
  headMatches : ∀ n ≤ 12,blockMatch (nodes A) w U a n ↔ n ≤ row.val
  residualMatches : ∀ n ≤ 12,blockMatch (nodes A) (1-z•w) U a n ↔
    ¬(∃ j∈minimumEightPrefixRows M,j.val<n ∧ row < j ∧ nodes A j=a)
  scalarFirst : blockMatch (nodes A) (1:Fin 18→ℝ) U a row.val
  transverseFirst :
    ¬blockMatch (nodes A) ((cardinalInput a).eval a•(1:Fin 18→ℝ)+companion.eval a•w)
      U a (row.val+1)

/-- Choose the unique literal inverse head at each genuine common
root, not a rational interpolation of unaudited opening positions. -/
theorem actual_minimum_common_literal_ties
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q)
    (Qne : Q≠0) (Qdeg : Q.natDegree≤2)
    (J : Finset ℝ) (genuine : ∀ a∈J,originalLobattoClockD a=0 ∧ Q.eval a=0) :
    ∃ z : ℝ→ℝ,∀ a∈J,Nonempty (MinimumCommonLiteralTie M w Q a (z a)) := by
  have chosen (a : ℝ) (aj : a∈J) : ∃ z : ℝ,Nonempty (MinimumCommonLiteralTie M w Q a z) := by
    obtain ⟨ar,qr⟩ := genuine a aj
    obtain ⟨p,pd,pe,i,iR,ia,bi,wi,first,trans,later⟩ :=
      actual_minimum_common_root_transverse_opening strict ho f6 last D F prot Head
        inside w4 quiet M marker gU rel Qne Qdeg ar qr
    have a0 : a≠0 := by
      intro zero
      rw [zero] at ar
      norm_num [originalLobattoClockD] at ar
    have pair : (w i)⁻¹*w i=1 := inv_mul_cancel₀ wi
    obtain ⟨h,r,s,k⟩ := minimum_common_fibre_marks strict last prot M a0
      iR ia wi pair first (fun j jR ij own=>(later j jR ij own).2) trans
    exact ⟨(w i)⁻¹,⟨⟨i,iR,ia,bi,wi,pair,first,later,p,pd,pe,trans,h,r,s,k⟩⟩⟩
  let z (a : ℝ) := if h : a∈J then Classical.choose (chosen a h) else 0
  refine ⟨z,fun a aj=>?_⟩
  rw [show z a=Classical.choose (chosen a aj) from dif_pos aj]
  exact Classical.choose_spec (chosen a aj)

#print axioms actual_minimum_common_literal_ties

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
