module

public import ERKQuarticPhysicalHeadPairs
public import RKThreeHeadPairStarter
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Three quartic head clocks already trigger the exact five-pair census -/
namespace RKResearch.Certified.Graded

open RKResearch
open scoped Matrix BigOperators Classical

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- Earn the native exact physical pair theorem's four-label ingress
from only three head labels. The genuinely paid quartic square tests
already prohibit the exact pair forced by the smaller count. -/
theorem actual_quartic_head_four_labels_of_three
    (ho : HasOrder p A b) (paid : 12≤p)
    (w : Fin s→K) (quartic : w∈zeroSpace A 4)
    (twelve : (physicalWeightSites b).card=12)
    (seven : (physicalWeightedClocks (nodes A) b).card=7)
    (three : 3≤(physicalWeightedClocks (nodes A) (fun i=>b i*w i)).card)
    (scores : ∀ a∈physicalWeightedClocks (nodes A) b,physicalClockPool (nodes A) b a≠0) :
    4≤(physicalWeightedClocks (nodes A) (fun i=>b i*w i)).card := by
  let c := nodes A
  let L := physicalWeightedClocks c b
  let H := physicalWeightedClocks c (fun i=>b i*w i)
  have inL : H⊆L := by
    intro a ha
    obtain ⟨i,ci,nz⟩ := mem_physical_weighted_clocks.mp ha
    exact mem_physical_weighted_clocks.mpr ⟨i,ci,(mul_ne_zero_iff.mp nz).1⟩
  have eqProbe (z : Fin s→K) (k : ℕ) :
      (∑ i : Fin s,(b i*z i)*c i^k)=probe A b k z := by
    simp only [probe,row_apply,dotProduct,c]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have small : H.card≤7 := (Finset.card_le_card inL).trans_eq seven
  have first : ∀ a,physicalClockPool c (fun i=>b i*w i) a=0 := by
    apply all_physical_clock_pools_zero_of_moments c _ 7 small
    intro k kt
    rw [eqProbe w k]
    exact probe_zeroSpace ho (by omega) quartic
  have sat : ∀ a∈H,2≤(physicalLivingClockSlice c b a).card :=
    fun a ha=>balanced_head_clock_living_count ha (first a)
  have square : w*w∈zeroSpace A 8 := zeroSpace_mul quartic quartic
  have squareClocks : physicalWeightedClocks c (fun i=>b i*(w i)^2)⊆H := by
    intro a ha
    obtain ⟨i,ci,nz⟩ := mem_physical_weighted_clocks.mp ha
    have wi : w i≠0 := by
      intro z
      simp [z] at nz
    exact mem_physical_weighted_clocks.mpr ⟨i,ci,mul_ne_zero (mul_ne_zero_iff.mp nz).1 wi⟩
  have notShort (hs : H.card≤3) (a : K) (ha : a∈H) :
      (physicalLivingClockSlice c b a).card≠2 := by
    intro two
    have vanish : ∀ a,physicalClockPool c (fun i=>b i*(w i)^2) a=0 := by
      apply all_physical_clock_pools_zero_of_moments c _ 4
        ((Finset.card_le_card squareClocks).trans (hs.trans (by decide)))
      intro k kt
      have exactSquare : (∑ i : Fin s,(b i*(w i)^2)*c i^k)=probe A b k (w*w) := by
        simpa only [Pi.mul_apply,pow_two] using eqProbe (w*w) k
      rw [exactSquare]
      exact probe_zeroSpace ho (by omega) square
    obtain ⟨i,j,_,_,_,nonzero⟩ := balanced_exact_live_pair_second ha (first a) two
      (scores a (inL ha))
    exact nonzero (vanish a)
  have counts : (∑ a∈L,(physicalLivingClockSlice c b a).card)=12 :=
    (sum_living_clock_counts c b).trans twelve
  obtain ⟨a,ha,exactPair⟩ := some_exact_pair_of_three_head_clocks L H inL
    (fun a=>(physicalLivingClockSlice c b a).card) seven counts three
    (fun _ e=>living_clock_slice_positive e) sat
  change 4≤H.card
  by_contra! tooFew
  exact notShort (by omega) a ha exactPair

#print axioms actual_quartic_head_four_labels_of_three

end
end RKResearch.Certified.Graded
end
