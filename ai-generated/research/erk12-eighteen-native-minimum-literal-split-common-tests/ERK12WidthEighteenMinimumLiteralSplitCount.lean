module
public import ERK12WidthEighteenMinimumDistinctNonzeroPrefix
public import ERKNativeLiteralSplitEventCount

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}
variable {t : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)}

/-- Literal original exterior rows reached at a physical cut. -/
def minimumExteriorRowsBefore (M : MinimumThreeUnitPlacedMasks A b t U)
    (n : ℕ) : Finset (Fin 18) :=
  (minimumEightPrefixRows M).filter (fun i=>i.val<n)

theorem minimum_mem_exterior_rows_before
    {M : MinimumThreeUnitPlacedMasks A b t U} {n : ℕ} {i : Fin 18} :
    i∈minimumExteriorRowsBefore M n ↔ i∈minimumEightPrefixRows M ∧ i.val<n :=
  Finset.mem_filter

abbrev minimumLiteralOpeningLabels (M : MinimumThreeUnitPlacedMasks A b t U)
    (J : Finset ℝ) (n : ℕ) : Finset ℝ :=
  literalOpeningLabels (minimumExteriorRowsBefore M n) (nodes A) J

abbrev minimumLiteralResidualLabels (M : MinimumThreeUnitPlacedMasks A b t U)
    (J : Finset ℝ) (n : ℕ) : Finset ℝ :=
  literalResidualLabels (minimumExteriorRowsBefore M n) (nodes A) J

/-- Every measured original exterior row spends exactly one of the
two event counts, through any physical cut and in particular all
eight before the suffix marker. Unknown zero-clock head and repeated
common clock events are counted at their own actual row. -/
theorem actual_minimum_literal_split_count
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    (F : MinimumDelayedVisibleGrowth A b t)
    {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {Q : ℝ[X]} (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (J : Finset ℝ) (common : ∀ a : ℝ,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0) :
    (∀ n : ℕ,(minimumLiteralOpeningLabels M J n).card+
      (minimumLiteralResidualLabels M J n).card=(minimumExteriorRowsBefore M n).card) ∧
      (minimumLiteralOpeningLabels M J 12).card+(minimumLiteralResidualLabels M J 12).card=8 := by
  let R := minimumEightPrefixRows M
  let c := nodes A
  have triple := minimum_prefix_clock_no_three strict ho f6 F Head w4 quiet M flags
  have total (n : ℕ) : (minimumLiteralOpeningLabels M J n).card+
      (minimumLiteralResidualLabels M J n).card=(minimumExteriorRowsBefore M n).card := by
    apply literal_split_event_count
    · intro i iR j jR ij eq
      obtain ⟨_,ar,qr⟩ := flags.repeated i (minimum_mem_exterior_rows_before.mp iR).1
        j (minimum_mem_exterior_rows_before.mp jR).1 (ne_of_lt ij) eq
      rw [←eq]
      exact (common (c i)).mpr ⟨ar,qr⟩
    · intro i iR j jR k kR ij jk a b'
      exact triple i (minimum_mem_exterior_rows_before.mp iR).1
        j (minimum_mem_exterior_rows_before.mp jR).1
        k (minimum_mem_exterior_rows_before.mp kR).1 ij jk a b'
  have full : minimumExteriorRowsBefore M 12=R := by
    ext i
    refine ⟨fun hi=>(minimum_mem_exterior_rows_before.mp hi).1,fun hi=>?_⟩
    exact minimum_mem_exterior_rows_before.mpr
      ⟨hi,((minimum_eight_prefix_rows_actual M).2 i hi).1⟩
  refine ⟨total,?_⟩
  rw [total,full]
  exact (minimum_eight_prefix_rows_actual M).1

#print axioms actual_minimum_literal_split_count

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
