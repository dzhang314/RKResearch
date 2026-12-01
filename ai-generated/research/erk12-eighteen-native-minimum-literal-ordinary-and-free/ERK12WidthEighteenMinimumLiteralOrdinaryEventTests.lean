module
public import ERK12WidthEighteenMinimumLiteralSplitCount
public import ERK12WidthEighteenMinimumLiteralBlockMatch
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

/-- At a noncommon clock, use the head at a numerator pole and the
ordinary constant otherwise; original numeric-zero constants are
anchored away. -/
def minimumCoprimeNumeratorFeature {K : Type*} [Field K]
    (Q : K[X]) (w : Fin 18→K) (a : K) : Fin 18→K :=
  if Q.eval a=0 then w else if a=0 then 0 else 1

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}
variable {t : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)}
variable {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]} {a : ℝ} {J : Finset ℝ} {n : ℕ}

/-- At an ordinary clock, residual presence is exactly a reached
exterior row. No false later completion is attributed to a foreign
clock or to numeric zero. -/
theorem minimum_literal_ordinary_residual_at
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (common : ∀ x : ℝ,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    (ordinary : a∉J) :
    a∈minimumLiteralResidualLabels M J n ↔
      ∃ j∈minimumEightPrefixRows M,j.val<n ∧ nodes A j=a := by
  change a∈(((minimumExteriorRowsBefore M n).image (nodes A) \ J) ∪
    (completionRows (minimumExteriorRowsBefore M n) (nodes A)).image (nodes A)) ↔ _
  constructor
  · intro seen
    rcases Finset.mem_union.mp seen with single|repeatLabel
    · obtain ⟨j,jS,own⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp single).1
      obtain ⟨jR,early⟩ := minimum_mem_exterior_rows_before.mp jS
      exact ⟨j,jR,early,own⟩
    · obtain ⟨j,doneJ,own⟩ := Finset.mem_image.mp repeatLabel
      obtain ⟨jS,i,iS,ij,eq⟩ := mem_completion_rows.mp doneJ
      obtain ⟨_,model,van⟩ := flags.repeated i (minimum_mem_exterior_rows_before.mp iS).1
        j (minimum_mem_exterior_rows_before.mp jS).1 (ne_of_lt ij) eq
      rw [eq,own] at model van
      exact (ordinary ((common a).mpr ⟨model,van⟩)).elim
  · rintro ⟨j,jR,early,own⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨j,minimum_mem_exterior_rows_before.mpr ⟨jR,early⟩,own⟩,ordinary⟩))

/-- Bind the ordinary event to the true scalar/head feature. The
physical index zero is tested separately and never spends an event;
a distinct numeric-zero exterior row must spend its real head. -/
theorem actual_minimum_literal_ordinary_event_test
    (strict : ∀ i j,i≤j→A i j=0)
    (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (common : ∀ x : ℝ,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    (ordinary : a∉J) (room : n≤12) :
    a∈minimumLiteralResidualLabels M J n ↔
      ¬blockMatch (nodes A) (minimumCoprimeNumeratorFeature Q w a) U a n := by
  rw [minimum_literal_ordinary_residual_at flags common ordinary,
    actual_minimum_block_match_iff_exterior_zeros prot M (minimumCoprimeNumeratorFeature Q w a) a room]
  constructor
  · rintro ⟨i,iR,early,own⟩ clear
    have atI := clear i early ((minimum_eight_prefix_rows_actual M).2 i iR).2.2 own
    by_cases atZero : a=0
    · have c0 : nodes A i=0 := own.trans atZero
      have q0 : Q.eval a=0 := by
        rw [atZero]
        exact flags.atZero i iR c0
      rw [minimumCoprimeNumeratorFeature,ite_eq_left q0] at atI
      exact zeroLoud i iR c0 atI
    · have q0 : Q.eval a≠0 := by
        intro van
        have p := flags.scalar i iR
        rw [own,van,zero_mul] at p
        exact ordinary ((common a).mpr ⟨(mul_eq_zero.mp p).resolve_left atZero,van⟩)
      rw [minimumCoprimeNumeratorFeature,ite_eq_right q0,ite_eq_right atZero,Pi.one_apply] at atI
      exact one_ne_zero atI
  · intro detected
    by_contra missing
    apply detected
    intro i early outside own
    by_cases isOrigin : i=0
    · subst i
      have a0 : a=0 := own.symm.trans (minimum_strict_origin_clock_zero strict)
      rw [a0]
      by_cases qz : Q.eval 0=0
      · rw [minimumCoprimeNumeratorFeature,ite_eq_left qz]
        exact (show w 0=0 from origin_zeroSpace strict 4 w4)
      · rw [minimumCoprimeNumeratorFeature,ite_eq_right qz,if_pos (show (0:ℝ)=0 from rfl)] <;> rfl
    · have iR := (minimum_eight_prefix_rows_iff last prot M i).mpr
        ⟨early.trans_le room,isOrigin,outside⟩
      exact (missing ⟨i,iR,early,own⟩).elim

#print axioms actual_minimum_literal_ordinary_event_test

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
