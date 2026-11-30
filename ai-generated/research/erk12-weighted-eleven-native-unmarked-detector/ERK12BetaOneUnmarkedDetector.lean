module
public import ERK12BetaOneUnmarkedChart
public import ERK12BetaOneFixedFiveCutoff
public import RKCert.ReviewedNative.ERK11NativeNewtonFrame

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Reverse Module ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K} {r : ℕ}

abbrev betaDetectorIndex : Fin 6→Fin 16 := detectorIndex 5 (by decide)

/-- A true paid h-response, with the zero clock included in its
five tests, forces all six literal suffix positions to be active
and to have distinct physical numerical clocks. -/
theorem beta_one_actual_detector_fills_six (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (enough : 5≤(betaOneSites A b).card) :
    Function.Injective (fun j : Fin 6=>reflectedClock A (betaDetectorIndex j)) ∧
      ∃ v∈treeSpace A 5,LateSix v ∧
        (∀ j : Fin 6,betaOneH A b (betaDetectorIndex j)*v (betaDetectorIndex j)≠0) := by
  classical
  obtain ⟨v,hv,late,k,visible⟩ := beta_one_eleven_earns_positive_late_tap (s:=15) ha ho paid cutTen
  let y := reflectedClock A
  let h := betaOneH A b
  let S := detectorCharges h y v
  have eq := beta_one_annih_five_eq_band ha ho paid enough
  have memE (u : Fin 16→K) : u∈treeSpace A 5 ↔ ∀ j<5,clockMoment h y u j=0 :=
    beta_mem_of_clock_band_annih eq u
  have nonempty : S.Nonempty := by
    by_contra no
    have zero (z : K) : clockCharge h y v z=0 := by
      by_contra live
      obtain ⟨i,zi,_⟩ := clockCharge_nonzero_witness live
      exact no ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,zi⟩,live⟩⟩
    have parts (z : K) : clockPart y z v∈treeSpace A 5 := by
      apply (memE _).mpr
      intro j _
      rw [component_clockMoment,zero z,zero_mul]
    exact visible (beta_one_late_no_positive_with_clock_parts ha ho paid hv late parts
      (k.val+1) (by omega) (by have :=k.isLt;omega))
  have mom (q : ℕ) (small : q<5) : ∑ z∈S,clockCharge h y v z*z^q=0 := by
    rw [show S=detectorCharges h y v from rfl,←detectorMoment_grouped]
    exact (memE v).mp hv q small
  have low : 6≤S.card := by
    by_contra nb
    have zero := detect_with_constant S (clockCharge h y v) 5 (by omega) mom
    obtain ⟨z,hz⟩ := nonempty
    exact (Finset.mem_filter.mp hz).2 (zero z hz)
  let idx := betaDetectorIndex
  let f : Fin 6→K := fun j=> y (idx j)
  let U : Finset (Fin 6) := Finset.univ.filter (fun j=>h (idx j)*v (idx j)≠0)
  have cover : S⊆U.image f := by
    intro z hz
    obtain ⟨i,ci,nz⟩ := clockCharge_nonzero_witness (Finset.mem_filter.mp hz).2
    have li : (10 : ℕ) ≤ (i : ℕ) := by
      by_contra no
      exact nz (by rw [beta_lateAt_ten_of_lateSix late i (by omega),mul_zero])
    let j : Fin 6 := ⟨i.val-10,by have :=i.isLt;omega⟩
    have ij : idx j=i := Fin.ext (by change 10+(i.val-10)=i.val;omega)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [ij]⟩,
      by change y (idx j)=z; rwa [ij]⟩
  have uLow : 6≤U.card := low.trans ((Finset.card_le_card cover).trans Finset.card_image_le)
  have full : U=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simpa only [Finset.card_univ,Fintype.card_fin] using uLow)
  have cU : U.card=6 := by rw [full,Finset.card_univ,Fintype.card_fin]
  have big : 6≤(U.image f).card := low.trans (Finset.card_le_card cover)
  have img : (U.image f).card=U.card := by
    rw [cU]
    exact le_antisymm (Finset.card_image_le.trans cU.le) big
  have inj := Finset.injOn_of_card_image_eq img
  refine ⟨fun i j e=>inj (by simp [full]) (by simp [full]) e,v,hv,late,?_⟩
  intro j
  have hu : j∈U := by rw [full];exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hu).2

/-- Actual unmarked weighted order yields the chronological Newton
frame, now with the literal coefficient row b (not a fake ordinary
weight or an optional compensated final stage). -/
theorem beta_one_actual_unmarked_newton (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (wide : 6≤(betaOneSites A b).card) :
    ∃ u∈treeSpace A 5,LateSix u ∧ Nonempty (NativeNewtonFrame A b 5 (betaOneH A b) 0 u) := by
  obtain ⟨inj,u,hu,late,prod⟩ := beta_one_actual_detector_fills_six ha ho paid (by omega)
  have d (j : Fin 6) : betaOneH A b (betaDetectorIndex j)≠0 := (mul_ne_zero_iff.mp (prod j)).1
  have uv (j : Fin 6) : u (betaDetectorIndex j)≠0 := (mul_ne_zero_iff.mp (prod j)).2
  have none (i : Fin 16) (li : (10+5+1 : ℕ) ≤ (i : ℕ)) : betaOneH A b i=0 := by have :=i.isLt;omega
  let chart := beta_one_wide_actual_unmarked_chart ha ho paid wide
  exact ⟨u,hu,late,⟨build_native_newton_frame ha (by decide) (by decide) chart inj none d uv hu
    (beta_lateAt_ten_of_lateSix late)⟩⟩

#print axioms beta_one_actual_detector_fills_six
#print axioms beta_one_actual_unmarked_newton

end
end RKResearch.Certified.Graded.WeightedNative
end
