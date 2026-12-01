module
public import ERK12WidthEighteenMinimumCommonPairGeometry
public import ERKNativeLiteralClockBudget

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Every original exterior clock consists of at most two physical
rows. Opposite raw/living status applies to each literal pair. -/
theorem minimum_prefix_clock_no_three
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {Q : ℝ[X]} (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q) :
    let R := minimumEightPrefixRows M
    let c := nodes A
    ∀ i∈R,∀ j∈R,∀ k∈R,i < j → j < k → c i=c j → c j=c k → False := by
  dsimp only
  let R := minimumEightPrefixRows M
  let c := nodes A
  have opposite (i j : Fin 18) (iR : i∈R) (jR : j∈R) (ne : i≠j) (same : c i=c j) :
      (b i=0 ∧ b j≠0) ∨ (b i≠0 ∧ b j=0) := by
    rcases actual_minimum_common_pair_raw_living strict ho f6 F Head w4 quiet M flags iR jR ne same
      with h|h
    · exact Or.inl ⟨h.1,h.2.2.1⟩
    · exact Or.inr ⟨h.2.2.1,h.1⟩
  intro i iR j jR k kR ij jk a b'
  have p := opposite i j iR jR (ne_of_lt ij) a
  have q := opposite j k jR kR (ne_of_lt jk) b'
  have r := opposite i k iR kR (ne_of_lt (ij.trans jk)) (a.trans b')
  rcases p with ⟨iz,jn⟩|⟨inz,jz⟩
  · rcases q with ⟨jz,_⟩|⟨_,kz⟩
    · exact jn jz
    · exact r.elim (fun h=>h.2 kz) (fun h=>h.1 iz)
  · rcases q with ⟨_,kn⟩|⟨jn,_⟩
    · exact r.elim (fun h=>inz h.1) (fun h=>kn h.2)
    · exact jn jz

/-- Exact physical row count, distinguishing the repeated clocks
from the duplicate rows. Off the common-root chart every original
exterior label is distinct. On the common-root chart at most two
physical rows can share one clock, with a stricter budget if an
additional literal numeric zero is present. -/
theorem actual_minimum_nonzero_distinct_clock_budget
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {Q : ℝ[X]} (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (Qnz : Q≠0) (Qd : Q.natDegree≤2) :
    let R := minimumEightPrefixRows M
    let c := nodes A
    (R.image c).card+(completionRows R c).card=8 ∧ (completionRows R c).card≤2 ∧
      ((∃ i∈R,c i=0) → (R.image c).card≥7) ∧
      ((∀ x,originalLobattoClockD x=0 → Q.eval x≠0) → (R.image c).card=8) := by
  dsimp only
  let R := minimumEightPrefixRows M
  let c := nodes A
  have eight : R.card=8 := (minimum_eight_prefix_rows_actual M).1
  have noThree := minimum_prefix_clock_no_three strict ho f6 F Head w4 quiet M flags
  have inj := completion_clock_inj_of_no_three R c noThree
  obtain ⟨_,capacity,zeroCapacity,coprime⟩ := minimum_nonzero_completed_clock_budget flags Qnz Qd
  have total := (literal_distinct_plus_completions_eq_rows R c).trans eight
  have repeats : (completionRows R c).card ≤ 2 := by
    rwa [Finset.card_image_of_injOn inj] at capacity
  refine ⟨total,repeats,?_,?_⟩
  · intro found
    have sure := zeroCapacity found
    rw [Finset.card_image_of_injOn inj] at sure
    change (R.image c).card≥7
    omega
  · intro no
    have noRepeatImage := congrArg Finset.card (coprime no)
    rw [Finset.card_image_of_injOn inj,Finset.card_empty] at noRepeatImage
    change (R.image c).card=8
    omega

#print axioms minimum_prefix_clock_no_three
#print axioms actual_minimum_nonzero_distinct_clock_budget
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
