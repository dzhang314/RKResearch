module
public import ERK12WidthEighteenSpillSpread

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The actual minimal-width equality sextic is the full original
quintic clock spread. There is no additional sextic direction,
while the quintic itself cannot be clock stable. -/
theorem actual_minimum_quintic_clock_spread_exact
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) :
    (¬ (zeroSpace A 5).map (diag (nodes A))≤zeroSpace A 5) ∧
    zeroSpace A 6=sharpForwardClockSpread A := by
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have sep : PolySeparated A 6 :=
    PolySeparated.of_coeff (explicit_coeff_separated strict ho (q:=6) (by decide))
  have no : ¬ (zeroSpace A 5).map (diag (nodes A))≤zeroSpace A 5 := by
    intro stable
    have gain := clock_invariant_intermediate_gain (j:=5) strict sep (U:=zeroSpace A 5)
      le_rfl (zeroSpace_mono A (by decide : 5≤6)) stable 3 (by decide)
    change WidthPureRank A 5+3≤WidthPureRank A 6 at gain
    omega
  have low : zeroSpace A 5≤sharpForwardClockSpread A := le_sup_left
  have grow : zeroSpace A 5<sharpForwardClockSpread A :=
    lt_of_le_of_ne low (fun e=>no (le_sup_right.trans e.ge))
  have rank := Submodule.finrank_lt_finrank_of_lt grow
  change WidthPureRank A 5<finrank K (sharpForwardClockSpread A) at rank
  refine ⟨no,(Submodule.eq_of_le_of_finrank_le (sharpForwardClockSpread_le A) ?_).symm⟩
  change WidthPureRank A 6≤finrank K (sharpForwardClockSpread A)
  omega

/-- The exact cyclic one-head description of the actual minimum
sextic, with its true maximal clock-stable quintic core. No raw
coordinate or later saturation hypothesis is needed. -/
theorem actual_minimum_quintic_one_head
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) :
    ∃ (r : ℕ) (U : Submodule K (Fin 18→K)) (w : Fin 18→K),
      0<r ∧ r≤5 ∧ U.map (diag (nodes A))≤U ∧ U≤zeroSpace A 5 ∧
      finrank K U+r=5 ∧ zeroSpace A 5=chain (diag (nodes A)) U w r ∧
      zeroSpace A 6=chain (diag (nodes A)) U w (r+1) ∧
      (∀ j<r,(diag (nodes A)^j) w∈zeroSpace A 5) ∧
      (diag (nodes A)^r) w∉zeroSpace A 5 := by
  obtain ⟨escape,full⟩ := actual_minimum_quintic_clock_spread_exact strict ho f6
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have room : finrank K (sharpForwardClockSpread A)≤finrank K (zeroSpace A 5)+1 := by
    rw [←full]
    change WidthPureRank A 6≤WidthPureRank A 5+1
    omega
  obtain ⟨r,U,w,rp,stable,lo,_,head,paid,unpaid,dimension⟩ :=
    single_head room escape
  change WidthPureRank A 5=finrank K U+r at dimension
  have plus : zeroSpace A 6=chain (diag (nodes A)) U w (r+1) := by
    rw [full]
    unfold sharpForwardClockSpread
    rw [head]
    exact clock_chain_next stable rp
  exact ⟨r,U,w,rp,by omega,stable,lo,by omega,head,plus,paid,unpaid⟩

/-- A truly clock-stable pure sextic has paid forward gain three
at grade seven. The scalar separation remains at grade six;
no unearned ordinary grade-seven separation is assumed. -/
theorem actual_minimum_clock_stable_F6_gains_three
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (stable : (zeroSpace A 6).map (diag (nodes A))≤zeroSpace A 6) :
    9≤WidthPureRank A 7 := by
  have sep : PolySeparated A 6 :=
    PolySeparated.of_coeff (explicit_coeff_separated strict ho (q:=6) (by decide))
  have gain := clock_invariant_outgoing strict sep (U:=zeroSpace A 6) le_rfl stable
  change WidthPureRank A 6+3≤WidthPureRank A 7 at gain
  omega

#print axioms actual_minimum_quintic_clock_spread_exact
#print axioms actual_minimum_quintic_one_head
#print axioms actual_minimum_clock_stable_F6_gains_three

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
