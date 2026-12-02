module

public import ERKActualLobattoMixedPools
public import RKClockSingletonFromPairedHead
public import RKSignedPhysicalHeadPairReads
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Original order-twelve paired quartic puts the quadratic row on one clock -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem reflected_head_label_image (w : Fin 18→K) :
    physicalWeightedClocks (reflectedClock A) w=
      (physicalWeightedClocks (nodes A) w).image (fun x : K=>1-x) := by
  ext a
  constructor
  · intro hy
    obtain ⟨i,iy,he⟩ := mem_physical_weighted_clocks.mp hy
    exact Finset.mem_image.mpr ⟨nodes A i,mem_physical_weighted_clocks.mpr ⟨i,rfl,he⟩,iy⟩
  · intro yc
    obtain ⟨x,xt,xa⟩ := Finset.mem_image.mp yc
    obtain ⟨i,ic,act⟩ := mem_physical_weighted_clocks.mp xt
    exact mem_physical_weighted_clocks.mpr ⟨i,(congrArg (fun z : K=>1-z) ic).trans xa,act⟩

/-- The true low-order adjoint rank cap and the exact physical head
pair give the singleton quadratic result. The zero mixed pools
are taken from the actual marked product argument, not from pool
pairing at only the original scored clocks. -/
theorem actual_stable_quartic_paired_quadratic_singleton
    (ho : HasOrder 12 A b) (B : LowReverseBand A b)
    {w : Fin 18→K} (quartic : w∈zeroSpace A 4)
    (five : (physicalWeightedClocks (nodes A) (fun i=>b i*w i)).card=5)
    (two : ∀ a∈physicalWeightedClocks (nodes A) (fun i=>b i*w i),
      (physicalLivingClockSlice (nodes A) b a).card=2)
    (first : ∀ a,physicalClockPool (nodes A) (fun i=>b i*w i) a=0)
    (scores : ∀ a∈physicalWeightedClocks (nodes A) b,physicalClockPool (nodes A) b a≠0)
    (mixed : ∀ a,physicalClockPool (reflectedClock A) (fun i=>quadraticSeed A b i*w i) a=0) :
    (physicalWeightedClocks (reflectedClock A) (quadraticSeed A b)).card≤1 := by
  let c := nodes A
  let y := reflectedClock A
  let h := quadraticSeed A b
  let H := physicalWeightedClocks c (fun i=>b i*w i)
  have positive : 0<H.card := by change H.card=5 at five; omega
  obtain ⟨a,active⟩ := Finset.card_pos.mp positive
  have scored : a∈physicalWeightedClocks c b := by
    obtain ⟨i,ci,nz⟩ := mem_physical_weighted_clocks.mp active
    exact mem_physical_weighted_clocks.mpr ⟨i,ci,(mul_ne_zero_iff.mp nz).1⟩
  obtain ⟨i,j,ij,ci,cj,hi,hj,wne,fibre⟩ := exact_living_pair_original_head_reads
    active (first a) (two a active) (scores a scored)
  have reflected_i : y i=1-a := congrArg (fun x : K=>1-x) ci
  have reflected_j : y j=1-a := congrArg (fun x : K=>1-x) cj
  have other (k : Fin 18) (atA : y k=1-a) (ki : k≠i) (kj : k≠j) :
      b k*w k=0 := by
    by_contra act
    have original : c k=a := by
      change (1:K)-c k=1-a at atA
      exact sub_right_inj.mp atA
    have live := mem_physical_living_clock_slice.mpr
      ⟨(mul_ne_zero_iff.mp act).1,original⟩
    rw [fibre,Finset.mem_insert,Finset.mem_singleton] at live
    exact live.elim ki kj
  have one : h∈primitiveBack A b 1 := by
    exact adjointFlag_credit (monomialCredit A b) 0 (monomial_mem_credit 0 1 (by decide))
  have mark (k : ℕ) : (diag y^k) h∈primitiveBack A b (1+k) := by
    induction k with
    | zero =>
      simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply,Nat.add_zero] using one
    | succ k prev =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
      exact adjointFlag_clock (monomialCredit A b) (1+k) (Submodule.mem_map_of_mem prev)
  have inc : Monotone (primitiveBack A b) :=
    monotone_nat_of_le_succ (fun n=>adjointFlag_le_succ (monomialCredit A b) n)
  have marks (n : ℕ) (paid : n≤3) {k : ℕ} (bound : 1+k≤n) :
      (diag y^k) h∈back A b n := by
    rw [(B.exactRanks n paid).2]
    exact inc bound (mark k)
  have cap : (physicalWeightedClocks y (fun i=>b i*w i)).card≤5 := by
    rw [reflected_head_label_image (A:=A),←five]
    exact Finset.card_image_le
  exact reverse_head_at_most_one_clock_of_physical_pair y b w h
    (back A b 2) (back A b 3)
    ((B.exactRanks 2 (by decide)).1.le) ((B.exactRanks 3 (by decide)).1.le) B.twoEscapes
    (fun k hk=>marks 2 (by decide) (by omega)) (fun k hk=>marks 3 (by decide) (by omega))
    (weighted_quartic_mem_actual_low_third ho B quartic) cap
    (actual_quadratic_reflected_first_moments ho) mixed ij reflected_i reflected_j hi wne other

#print axioms actual_stable_quartic_paired_quadratic_singleton

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
