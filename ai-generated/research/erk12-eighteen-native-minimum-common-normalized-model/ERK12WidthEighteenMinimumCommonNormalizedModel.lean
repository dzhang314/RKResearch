module
public import ERK12WidthEighteenMinimumLiteralRealGrid
public import ERK12WidthEighteenMinimumLiteralClockEventAdapter
public import ERK12NativeCommonTieNormalization

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The exact real normalized model, paid by the actual transverse
early rows. The single removal of each common fixed clock leaves
the quotient head free to vanish at that clock. -/
structure MinimumCommonNormalizedModel
    {t : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)} (M : MinimumThreeUnitPlacedMasks A b t U)
    (w : Fin 18→ℝ) (Q : ℝ[X]) where
  grid : Finset ℝ
  five : grid.card=5
  roots : ∀ a : ℝ,a∈grid ↔ originalLobattoClockD a=0
  interior : ∀ a∈grid,0<a ∧ a<1
  shared : Finset ℝ
  sharedRoots : ∀ a : ℝ,a∈shared ↔ originalLobattoClockD a=0 ∧ Q.eval a=0
  sharedSubset : shared⊆grid
  q : ℝ[X]
  qNonzero : q≠0
  totalDegree : q.natDegree+shared.card=Q.natDegree
  Dsplit : originalLobattoPolynomial (K:=ℝ)=finiteClockFactors shared*originalDeflatedD grid shared
  Qsplit : Q=finiteClockFactors shared*q
  qOutside : ∀ a∈grid \ shared,q.eval a≠0
  z : ℝ→ℝ
  ties : ∀ a∈shared,Nonempty (MinimumCommonLiteralTie M w Q a (z a))
  pivot : ∀ a∈shared,q.eval a-a*(originalDeflatedD grid shared).eval a*z a≠0

/-- Actual real common numerator normalization with nondegenerate
physical pivots; the chart includes the empty common set. -/
theorem actual_minimum_common_normalized_model
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q)
    (Qne : Q≠0) (Qdeg : Q.natDegree≤2) :
    Nonempty (MinimumCommonNormalizedModel M w Q) := by
  obtain ⟨L,five,root,interior⟩ := minimum_real_lobatto_model_finset
  let J := trueCommonClockSet L Q
  have subset : J⊆L := fun _ h=>(mem_true_common_clock_set.mp h).1
  have common (a : ℝ) : a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0 := by
    change a∈trueCommonClockSet L Q ↔ _
    rw [mem_true_common_clock_set,root a]
  have root0 (a : ℝ) (al : a∈L) : a≠0 := ne_of_gt (interior a al).1
  have dsplit := original_deflated_D_split L J subset five (fun a al=>(root a).mp al)
  obtain ⟨q,qsplit,qn,qdegree,_,guard⟩ := common_clock_head_deflation L root0 Q Qne
  change Q=finiteClockFactors J*q at qsplit
  change J.card+q.natDegree=Q.natDegree at qdegree
  change ∀ a∈L \ J,q.eval a≠0 at guard
  obtain ⟨z,ties⟩ := actual_minimum_common_literal_ties strict ho f6 last D F prot Head inside w4 quiet
    M marker gU rel Qne Qdeg J (fun a aj=>(common a).mp aj)
  have pay (a : ℝ) (aj : a∈J) : q.eval a-a*(originalDeflatedD L J).eval a*z a≠0 := by
    obtain ⟨Z⟩ := ties a aj
    have i12 := ((minimum_eight_prefix_rows_actual M).2 Z.row Z.exterior).1
    have next : Z.row.val+1≤12 := by omega
    have loud : ¬blockMatch (nodes A) w U a (Z.row.val+1) := by
      intro h
      have e := (Z.headMatches _ next).mp h
      omega
    have tie : blockMatch (nodes A) (1-z a•w) U a (Z.row.val+1) := by
      apply (Z.residualMatches _ next).mpr
      rintro ⟨j,_,early,later,_⟩
      have lt : Z.row.val < j.val := later
      omega
    have d0 : (originalDeflatedD L J).eval a≠0 :=
      (original_deflated_D_eval_ne_iff L J a).mpr (fun seen=>(Finset.mem_sdiff.mp seen).2 aj)
    exact common_tie_normalized_pivot_ne_zero L J Q q (finiteClockFactors J) Z.companion
      ((common a).mp aj).1 (root0 a (subset aj)) d0 dsplit qsplit Z.companionEquation
      tie loud Z.transverseFirst
  exact ⟨⟨L,five,root,interior,J,common,subset,q,qn,(Nat.add_comm _ _).trans qdegree,
    dsplit,qsplit,guard,z,ties,pay⟩⟩

#print axioms actual_minimum_common_normalized_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
