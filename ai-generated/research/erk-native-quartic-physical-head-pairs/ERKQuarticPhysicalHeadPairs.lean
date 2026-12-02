module

public import RKLivingClockPairWitnesses
public import RKCert.ReviewedNative.GradedProducts

import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Actual order-twelve moments force exact physical quartic-head pairs -/
namespace RKResearch.Certified.Graded

open RKResearch
open scoped Matrix BigOperators Classical

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- The true order pays seven first moments and four second moments
of an actual quartic defect. Twelve living rows on seven scored
labels, with at least four nonzero living head labels, consequently
form five exact head pairs and two singleton labels. Numerical weights
are never pooled for the physical counts, nor assumed positive. -/
theorem actual_quartic_head_physical_living_pairs
    (ho : HasOrder p A b) (paid : 12≤p)
    (w : Fin s→K) (quartic : w∈zeroSpace A 4)
    (twelve : (physicalWeightSites b).card=12)
    (seven : (physicalWeightedClocks (nodes A) b).card=7)
    (four : 4≤(physicalWeightedClocks (nodes A) (fun i=>b i*w i)).card)
    (scores : ∀ a∈physicalWeightedClocks (nodes A) b,physicalClockPool (nodes A) b a≠0) :
    let c := nodes A
    let L := physicalWeightedClocks c b
    let H := physicalWeightedClocks c (fun i=>b i*w i)
    H.card=5 ∧
      (∀ a∈L,(physicalLivingClockSlice c b a).card=(if a∈H then 2 else 1)) ∧
      (∀ a,physicalClockPool c (fun i=>b i*w i) a=0) ∧
      ∀ a∈H,∃ i j : Fin s,i≠j ∧ physicalLivingClockSlice c b a={i,j} ∧
        w i≠w j ∧ physicalClockPool c (fun i=>b i*(w i)^2) a≠0 := by
  dsimp only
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
  have notShort (hs : H.card≤4) (a : K) (ha : a∈H) :
      (physicalLivingClockSlice c b a).card≠2 := by
    intro two
    have vanish : ∀ a,physicalClockPool c (fun i=>b i*(w i)^2) a=0 := by
      apply all_physical_clock_pools_zero_of_moments c _ 4
        ((Finset.card_le_card squareClocks).trans hs)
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
  obtain ⟨five,number⟩ := exact_five_physical_head_pairs L H inL
    (fun a=>(physicalLivingClockSlice c b a).card) seven counts four
    (fun _ e=>living_clock_slice_positive e) sat notShort
  refine ⟨five,number,first,fun a ha=>?_⟩
  exact balanced_exact_live_pair_second ha (first a)
    (by rw [number a (inL ha),ite_eq_left ha]) (scores a (inL ha))

#print axioms actual_quartic_head_physical_living_pairs

end
end RKResearch.Certified.Graded
end
