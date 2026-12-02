module

public import RKTwoHeadExactCubicQuartic
public import RKTwoHeadLivingClockFloor
public import ERKQuarticHeadPairStarter

@[expose] public section

/-! # Exact physical living pairs from a stable genuine two-head flag -/
namespace RKResearch.Certified.Graded

open RKResearch Module RKCert.OneEscape
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {s p : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- From the actual tight two-head rooms and their actual raw
intersection, the three-to-five rank/census needs no chronological
opening or special foreign marks. The seven nonzero pooled scores
and the twelve original living rows are explicit inputs. -/
theorem actual_stable_two_head_exact_living_pairs
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b) (paid : 12≤p)
    {U : Submodule K (Fin (s+1)→K)} {w : Fin (s+1)→K}
    (stable : U.map (diag (nodes A))≤U) (u3 : finrank K U=3)
    (five : zeroSpace A 5=chain (diag (nodes A)) U w 2)
    (six : zeroSpace A 6=chain (diag (nodes A)) U w 3)
    (gain : zeroSpace A 5<zeroSpace A 6)
    (raw : zeroSpace A 6 ⊓ (diag b).ker≤U)
    (twelve : (physicalWeightSites b).card=12)
    (seven : (physicalWeightedClocks (nodes A) b).card=7)
    (scores : ∀ a∈physicalWeightedClocks (nodes A) b,physicalClockPool (nodes A) b a≠0) :
    let c := nodes A
    let L := physicalWeightedClocks c b
    let H := physicalWeightedClocks c (fun i=>b i*w i)
    zeroSpace A 4=chain (diag c) U w 1 ∧ H.card=5 ∧
      (∀ a∈L,(physicalLivingClockSlice c b a).card=(if a∈H then 2 else 1)) ∧
      (∀ a,physicalClockPool c (fun i=>b i*w i) a=0) ∧
      ∀ a∈H,∃ i j : Fin (s+1),i≠j ∧ physicalLivingClockSlice c b a={i,j} ∧
        w i≠w j ∧ physicalClockPool c (fun i=>b i*(w i)^2) a≠0 := by
  dsimp only
  have quartic := (actual_two_head_exact_cubic_quartic strict ho
    ((by decide : 8≤12).trans paid) gain stable u3 five six).2.2
  have w4 : w∈zeroSpace A 4 := by
    rw [quartic]
    change w∈U⊔K∙((diag (nodes A)^0) w)
    rw [pow_zero,Module.End.one_eq_id,LinearMap.id_apply]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have three := three_living_clocks_of_paid_quadratic_head b (nodes A) w U
    (by rw [←six]; exact raw) (by rw [←five,←six]; exact gain)
  have four := actual_quartic_head_four_labels_of_three ho paid w w4 twelve seven three scores
  exact ⟨quartic,actual_quartic_head_physical_living_pairs ho paid w w4 twelve seven four scores⟩

#print axioms actual_stable_two_head_exact_living_pairs

end
end RKResearch.Certified.Graded
end
