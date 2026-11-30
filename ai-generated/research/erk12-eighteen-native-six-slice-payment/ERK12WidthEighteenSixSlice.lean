module
public import ERK12WidthEighteenRetainedSharpStep
public import ERK12PhysicalPaidRowTrace
import Mathlib.Data.Finset.Sort

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape
open ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}
variable {Q : SharpPaidRetraction A b} {cut : Fin 18}

def sharpSixEmbed (C : SharpRetainedCut Q.kept cut) : Fin 6 ↪o Fin 18 :=
  (retainedAtOrAfter Q.kept cut).orderEmbOfFin
    (by rw [retainedAtOrAfter_card C.kept,C.five])

theorem sharpSixEmbed_exact (C : SharpRetainedCut Q.kept cut) :
    sliceSlots (sharpSixEmbed C)=retainedAtOrAfter Q.kept cut := by
  apply Finset.image_orderEmbOfFin_univ

theorem actual_sharp_six_embed_protected
    (prot : SharpProtectedSuccessors A b) (C : SharpRetainedCut Q.kept cut) :
    sharpSixEmbed C 4=penultimate18 ∧ sharpSixEmbed C 5=Fin.last 17 := by
  let e := sharpSixEmbed C
  have mid : penultimate18∈sliceSlots e := by
    rw [sharpSixEmbed_exact C]
    exact mem_retainedAtOrAfter.mpr ⟨Q.living_kept prot.penLive,C.beforePen.le⟩
  have endIn : Fin.last 17∈sliceSlots e := by
    rw [sharpSixEmbed_exact C]
    exact mem_retainedAtOrAfter.mpr ⟨Q.living_kept prot.lastLive,Fin.le_last _⟩
  obtain ⟨j,hj⟩ := mem_sliceSlots.mp endIn
  have last : e 5=Fin.last 17 := by
    apply le_antisymm (Fin.le_last _) _
    rw [←hj]
    exact e.monotone (Fin.le_last j)
  obtain ⟨i,hi⟩ := mem_sliceSlots.mp mid
  have ne : i≠(5:Fin 6) := by
    intro yes
    rw [yes,last] at hi
    exact (by decide : Fin.last 17≠penultimate18) hi
  have i4 : i ≤ (4:Fin 6) := by
    change (i:ℕ)≤4
    have im := i.isLt
    have nin : (i:ℕ)≠5 := fun eq=>ne (Fin.ext eq)
    omega
  have penLe : penultimate18 ≤ e 4 := by
    rw [←hi]
    exact e.monotone i4
  have before : e 4 < Fin.last 17 := by
    rw [←last]
    exact e.strictMono (by decide)
  have lePen : e 4≤penultimate18 := by
    change (e 4:ℕ)≤16
    have valLess : (e 4:ℕ)<17 := before
    omega
  exact ⟨le_antisymm lePen penLe,last⟩

/-- Exactly one grade per h clock factor; original reverse credit
n indices through hP_(n−1), with the actual paid +2 offset. -/
theorem actual_sharp_hMark_back
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (n k : ℕ) (rn : n ≤ 4) (kn : k<n) :
    reflectedHMark A b k∈back A b n := by
  obtain ⟨band,_,_⟩ := actual_sharp_reverse_h_band ha ho f6
  rw [band n rn,weightedBand_eq_actual_clock_chain]
  exact ((clock_chain_le_iff (T:=diag (reflectedClock A)) (U:=⊥)
    (w:=quadraticSeed A b) n).mp le_rfl).2 k kn

theorem actual_sharp_h_payment
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (j : ℕ) (pay : j+3≤12) {v : Fin 18→K} (grade : v∈treeSpace A j) :
    row (quadraticSeed A b) v=0 := by
  have pd := actual_sharp_hMark_back ha ho f6 1 0 (by decide) (by decide)
  have kill := mem_annih.mp (back_annih ho j 1 pay pd) v grade
  simpa only [reflectedHMark,pow_zero,one_apply_eq_self] using kill

theorem actual_sharp_hY_payment
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (j : ℕ) (pay : j+4≤12) {v : Fin 18→K} (grade : v∈treeSpace A j) :
    row (quadraticSeed A b) (diag (reflectedClock A) v)=0 := by
  have pd := actual_sharp_hMark_back ha ho f6 2 1 (by decide) (by decide)
  have kill := mem_annih.mp (back_annih ho j 2 pay pd) v grade
  simpa only [reflectedHMark,pow_one,row_diag] using kill

/-- The actual adjoint hA has no third direction. A vector killing
the true h and hY rows also kills the true hA, even if the slope in
its affine representation happens to vanish. -/
theorem actual_sharp_hA_vanishes_of_h_hY
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v : Fin 18→K} (h0 : row (quadraticSeed A b) v=0)
    (h1 : row (quadraticSeed A b) (diag (reflectedClock A) v)=0) :
    row (quadraticSeed A b) (mat A v)=0 := by
  let H := quadraticSeed A b
  let Y := diag (reflectedClock A)
  have mm : H∈back A b 1 := by
    simpa only [reflectedHMark,pow_zero,one_apply_eq_self] using
      actual_sharp_hMark_back ha ho f6 1 0 (by decide) (by decide)
  have haIn := adjointFlag_transpose (A:=A) (b:=b) (pairCredit A b) 1
    (Submodule.mem_map_of_mem mm)
  obtain ⟨band,_,_⟩ := actual_sharp_reverse_h_band ha ho f6
  change mat A.transpose H∈back A b 2 at haIn
  rw [band 2 (by decide),weightedBand_eq_actual_clock_chain] at haIn
  have zero : chain Y (⊥ : Submodule K (Fin 18→K)) H 2≤(row v).ker := by
    apply (clock_chain_le_iff 2).mpr
    refine ⟨bot_le,fun k kp=>?_⟩
    change row v ((Y^k) H)=0
    rw [row_apply,dotProduct_comm,←row_apply]
    have alt : k=0∨k=1 := by omega
    rcases alt with rfl | rfl
    · simpa only [pow_zero,one_apply_eq_self,H] using h0
    · simpa only [pow_one,Y,row_diag,H] using h1
  have test := zero haIn
  change row v (mat A.transpose H)=0 at test
  rw [row_apply,dotProduct_comm,←row_apply,row_mat_transpose] at test
  exact test

#print axioms sharpSixEmbed_exact
#print axioms actual_sharp_six_embed_protected
#print axioms actual_sharp_h_payment
#print axioms actual_sharp_hY_payment
#print axioms actual_sharp_hA_vanishes_of_h_hY

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
