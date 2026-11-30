module
public import ERKNativeClockIntermediateGain
public import ERK12WidthEighteenSharpRemainingRanks
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint RKCert.OneEscape
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def sharpForwardClockSpread (A : Matrix (Fin 18) (Fin 18) K) :
    Submodule K (Fin 18→K) :=
  zeroSpace A 5 ⊔ (zeroSpace A 5).map (diag (nodes A))

theorem sharpForwardClockSpread_le (A : Matrix (Fin 18) (Fin 18) K) :
    sharpForwardClockSpread A≤zeroSpace A 6 :=
  sup_le (zeroSpace_mono A (by decide))
    (Submodule.map_le_iff_le_comap.mpr (diag_zeroSpace A 5))

private theorem sharp_spread_all_implies_noSpill
    (full : sharpForwardClockSpread A=zeroSpace A 6) :
    NoLivingSpill A b := by
  intro v pure
  rw [←full] at pure
  obtain ⟨u,hu,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp pure
  refine ⟨u+w,(zeroSpace A 5).add_mem hu hw,-w,(zeroSpace A 5).neg_mem hw,?_⟩
  ext i
  simp only [diag_apply,Pi.add_apply,Pi.neg_apply,reflectedClock,Pi.sub_apply,Pi.one_apply]
  ring

/-- Genuine sharp living spill forces the actual grade-five clock spread
to be a noninvariant, rank-six submodule strictly inside original F6. -/
theorem actual_sharp_spill_spread_frame
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) :
    finrank K (sharpForwardClockSpread A)=6 ∧
      ¬ (zeroSpace A 5).map (diag (nodes A))≤zeroSpace A 5 ∧
      ¬ (sharpForwardClockSpread A).map (diag (nodes A))≤sharpForwardClockSpread A := by
  let F := zeroSpace A 5
  let U := sharpForwardClockSpread A
  have f5 : WidthPureRank A 5=5 := actual_width18_quintic_pure_rank_five strict ho
  have sep : PolySeparated A 6 :=
    PolySeparated.of_coeff (explicit_coeff_separated strict ho (q:=6) (by decide))
  have between : U≤zeroSpace A 6 := sharpForwardClockSpread_le A
  have lower : F≤U := le_sup_left
  have notStable (S : Submodule K (Fin 18→K)) (lo : F≤S) (hi : S≤zeroSpace A 6)
      (stable : S.map (diag (nodes A))≤S) : False := by
    have gain := clock_invariant_intermediate_gain (j:=5) strict sep lo hi stable 3 (by decide)
    change WidthPureRank A 5+3≤WidthPureRank A 6 at gain
    omega
  have small : U<zeroSpace A 6 := lt_of_le_of_ne between (fun complete=>
    (actual_width18_sharp_requires_spill_and_live_peers strict ho f6).1
      (sharp_spread_all_implies_noSpill complete))
  have bottom : ¬F.map (diag (nodes A))≤F := notStable F le_rfl (lower.trans between)
  have grow : F<U := lt_of_le_of_ne lower (fun e=>bottom (le_sup_right.trans e.ge))
  have a := Submodule.finrank_lt_finrank_of_lt small
  have d := Submodule.finrank_lt_finrank_of_lt grow
  change finrank K U<WidthPureRank A 6 at a
  change WidthPureRank A 5<finrank K U at d
  exact ⟨by change finrank K U=6;omega,bottom,notStable U lower between⟩

/-- Full actual single head of the sharp spill. The final power is outside
the original F5, and its first extension is the genuine rank-six spread. -/
theorem actual_sharp_spill_one_head
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) :
    ∃ (r : ℕ) (U : Submodule K (Fin 18→K)) (w : Fin 18→K),
      0<r ∧ r≤5 ∧ U.map (diag (nodes A))≤U ∧ U≤zeroSpace A 5 ∧
      finrank K U+r=5 ∧ zeroSpace A 5=chain (diag (nodes A)) U w r ∧
      sharpForwardClockSpread A=chain (diag (nodes A)) U w (r+1) ∧
      (∀ j<r,(diag (nodes A)^j) w∈zeroSpace A 5) ∧
      (diag (nodes A)^r) w∉zeroSpace A 5 := by
  have f5 : WidthPureRank A 5=5 := actual_width18_quintic_pure_rank_five strict ho
  obtain ⟨rank,escape,_⟩ := actual_sharp_spill_spread_frame strict ho f6
  have room : finrank K (sharpForwardClockSpread A)≤finrank K (zeroSpace A 5)+1 := by
    change _≤WidthPureRank A 5+1
    omega
  obtain ⟨r,U,w,rp,stable,lo,_,head,paid,unpaid,dimension⟩ :=
    single_head room escape
  change WidthPureRank A 5=finrank K U+r at dimension
  have plus : sharpForwardClockSpread A=chain (diag (nodes A)) U w (r+1) := by
    unfold sharpForwardClockSpread
    rw [head]
    exact clock_chain_next stable rp
  exact ⟨r,U,w,rp,by omega,stable,lo,by omega,head,plus,paid,unpaid⟩

#print axioms actual_sharp_spill_spread_frame
#print axioms actual_sharp_spill_one_head

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
