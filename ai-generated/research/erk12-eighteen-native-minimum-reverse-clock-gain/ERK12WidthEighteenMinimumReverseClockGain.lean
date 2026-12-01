module
public import ERK12WidthEighteenSharpRemainingRanks
public import RKCert.ReviewedNative.ReverseClockGain

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- If the *full* original numerical annihilator of grade j+1 is
clock stable, the true reverse primitive and chronological gain
force r extra numerical dimensions over grade j. No assertion
that any smaller raw or adjoint bank equals the annihilator. -/
theorem actual_reverse_clock_invariant_annihilator_forces_gain
    {s p j r : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder p A b)
    (rpos : 0<r) (pay : j+2*r+1≤p)
    (inv : (annih (treeSpace A (j+1))).map (diag (reflectedClock A)) ≤
      annih (treeSpace A (j+1))) :
    finrank K (treeSpace A j)+r≤finrank K (treeSpace A (j+1)) := by
  let W := annih (treeSpace A (j+1))
  let Z := annih (treeSpace A j)
  have sub : W≤Z := annih_antitone (treeSpace_mono A (Nat.le_succ j))
  have tap : W.map (mat A.transpose)≤Z :=
    annih_map_transpose (mat_treeSpace A j)
  have mask : MaskInvariant (reflectedClock A) W :=
    clock_mask_invariant (fun _ hv=>inv (Submodule.mem_map_of_mem hv))
  have mass (u : Fin s→K) (hu : u∈W) : ∑ i,u i=0 := by
    have h := mem_annih.mp hu _ (one_mem_treeSpace A (j+1))
    simpa only [row_apply,dotProduct,Pi.one_apply,mul_one] using h
  have count := reverse_failed_clock_blocks (r:=r) ho W mask mass (by omega)
  have debt (P : K[X]) (allow : P.natDegree+1≤2*r) :
      mat A.transpose (weightedEval (reflectedClock A) b P)-
        weightedEval (reflectedClock A) b (primitive P)∈Z := by
    have h := reverse_primitive_next (A:=A) (b:=b) (2*r-2) P (by omega)
    have e : (2*r-2)+1=2*r-1 := by omega
    rw [e] at h
    exact primitiveBack_annih ho j (2*r-1) (by omega) h
  have gain := ordered_hermite_outgoing Fin.revPerm (mat A.transpose) (causal_transpose strict)
    (reflectedClock A) b W Z mask sub (fun _ hu=>tap (Submodule.mem_map_of_mem hu)) r count debt
  have wRank := finrank_annih (treeSpace A (j+1))
  have zRank := finrank_annih (treeSpace A j)
  change finrank K (annih (treeSpace A (j+1)))+r≤finrank K (annih (treeSpace A j)) at gain
  omega

/-- Original rank-six equality: the full rank-five E6 annihilator
cannot be clock invariant. The target is the entire true rank-seven
annihilator of E5, not a guessed minimum reverse flag. -/
theorem actual_minimum_E6_annihilator_not_clock_invariant
    {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) :
    ¬(annih (treeSpace A 6)).map (diag (reflectedClock A)) ≤ annih (treeSpace A 6) := by
  intro inv
  have frame := actual_width_eighteen_frame strict ho
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have changeRank := actual_reverse_clock_invariant_annihilator_forces_gain
    (j:=5) (r:=3) strict ho (by decide) (by decide) inv
  change WidthTreeRank A 5+3≤WidthTreeRank A 6 at changeRank
  rw [frame.numerical5,frame.numerical6,f5,f6] at changeRank
  omega

#print axioms actual_reverse_clock_invariant_annihilator_forces_gain
#print axioms actual_minimum_E6_annihilator_not_clock_invariant

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
