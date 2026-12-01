module
public import ERK12WidthEighteenSpreadPrefixTwoReads
public import ERK12WidthEighteenLivingClockCensus
public import ERK12WidthEighteenQZeroConstantMatching

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial ERK11BudgetFive RKCert.Endpoint RKCert.OneEscape
open ERK12.CardinalPair ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A true original living early row literally sees its own
constant on that fibre; a raw corrective column cannot clear it. -/
theorem sharp_living_prefix_constant_visible
    {cut i : Fin 18} (early : i < cut) (live : b i≠0) :
    ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) (nodes A i) cut.val := by
  rintro ⟨u,hu,read⟩
  have raw := (mem_sharpRawAnchoredBalanced.mp hu).1.1
  have z := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left live
  have readI := read i early rfl
  rw [z,Pi.one_apply] at readI
  exact zero_ne_one readI

/-- In the original late-line chart with at least ten true living
rows, some living row of the measured prefix has a nonzero genuine
fixed model clock when the delayed numerator is zero. Otherwise all
at least four original early living rows share numeric zero, but
actual independent local E6 reads allow at most two there. -/
theorem actual_qzero_spread_has_early_living_model
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (fewRaw : (physicalZeroSites b).card≤8)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η) :
    ∃ i : Fin 18,i < cut ∧ b i≠0 ∧ originalLobattoClockD (nodes A i)=0 := by
  classical
  by_contra none
  let L := physicalLivingSites b
  let S := L.filter (fun i=>i < cut)
  let U := L.filter (fun i=>¬i < cut)
  have early (i : Fin 18) (hi : i∈S) : i < cut := (Finset.mem_filter.mp hi).2
  have living (i : Fin 18) (hi : i∈S) : b i≠0 :=
    mem_physicalLivingSites.mp (Finset.mem_filter.mp hi).1
  have zero (i : Fin 18) (hi : i∈S) : nodes A i=0 := by
    by_contra offZero
    have offD : originalLobattoClockD (nodes A i)≠0 := fun root=>
      none ⟨i,early i hi,living i hi,root⟩
    exact sharp_living_prefix_constant_visible (early i hi) (living i hi)
      (actual_qzero_nonmodel_constant_matches core late Qzero offZero offD)
  have cap := actual_spread_prefix_living_fibre_two_slots strict ho f6 cut late line head S early living zero
  have tail : U ⊆ retainedAtOrAfter Ret.kept cut := by
    intro i hi
    obtain ⟨live,nat⟩ := Finset.mem_filter.mp hi
    exact mem_retainedAtOrAfter.mpr ⟨Ret.living_kept (mem_physicalLivingSites.mp live),le_of_not_gt nat⟩
  have lateCap := Finset.card_le_card tail
  rw [retainedAtOrAfter_card C.kept,C.five] at lateCap
  have part : S.card+U.card=L.card :=
    Finset.card_filter_add_card_filter_not (s:=L) (fun i=>i < cut)
  have total : (physicalZeroSites b).card+L.card=18 := physical_zero_live_count b
  omega

#print axioms sharp_living_prefix_constant_visible
#print axioms actual_qzero_spread_has_early_living_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
