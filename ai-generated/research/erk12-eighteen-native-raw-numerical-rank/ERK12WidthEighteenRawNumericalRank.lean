module
public import ERK12WidthEighteenAllRawQuintic
public import ERKNativeGhostRelativeRank

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Module Polynomial Reverse RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev sharpMaskedH (A : Matrix (Fin 18) (Fin 18) K) (b a : Fin 18→K) : Fin 18→K :=
  ghostRestrictRow a (quadraticSeed A b)

theorem actual_raw_h_sites_eq_masked :
    weightedSites (reflectedClock A) (sharpMaskedH A b b)=sharpRawHClockSites A b := by
  classical
  ext z
  rw [mem_weightedSites]
  constructor
  · rintro ⟨i,active,clock⟩
    have raw : b i=0 := by
      by_contra live
      exact active (by simp [sharpMaskedH,ghostRestrictRow,live])
    have hn : quadraticSeed A b i≠0 := by simpa [sharpMaskedH,ghostRestrictRow,raw] using active
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,raw,hn⟩,clock⟩
  · intro mark
    obtain ⟨i,hi,clock⟩ := Finset.mem_image.mp mark
    obtain ⟨raw,active⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨i,by simpa [sharpMaskedH,ghostRestrictRow,raw] using active,clock⟩

private theorem mask_keeps_raw_pairing (a : Fin 18→K) (P : K[X]) {v : Fin 18→K}
    (raw : v∈ghostSpace a) :
    row (weightedEval (reflectedClock A) (sharpMaskedH A b a) P) v=
      row (weightedEval (reflectedClock A) (quadraticSeed A b) P) v := by
  classical
  simp only [row_apply,dotProduct,weightedEval_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases live : a i=0
  · simp only [sharpMaskedH,ghostRestrictRow,if_pos live]
  · rw [(mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left live,mul_zero,mul_zero]

variable [CharZero K]

/-- Exact rank of the numerical E6 restriction to a literal raw
mask. The selection weight a is just a coordinate selector;
the original h, b, clocks and HasOrder theorem remain unchanged. -/
theorem actual_sharp_masked_numerical_codim_four
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (a : Fin 18→K) (marks : 4≤(weightedSites (reflectedClock A) (sharpMaskedH A b a)).card) :
    finrank K (ghostSpace a ⊓ treeSpace A 6 : Submodule K (Fin 18→K))+4=
      finrank K (ghostSpace a) := by
  let R := weightedBand (reflectedClock A) (sharpMaskedH A b a) 4
  have rankR : finrank K R=4 := weightedBand_rank _ _ _ marks
  have rawR : R≤ghostSpace a := by
    intro r hr
    obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hr
    apply mem_ghostSpace.mpr
    intro i
    by_cases raw : a i=0
    · rw [raw,zero_mul]
    · simp only [weightedEval_apply,sharpMaskedH,ghostRestrictRow,if_neg raw,mul_zero]
  have band := (actual_sharp_reverse_h_band strict ho f6).2.1
  have same : ghostSpace a ⊓ treeSpace A 6=ghostSpace a ⊓ annih R := by
    ext v
    simp only [Submodule.mem_inf]
    constructor
    · rintro ⟨raw,orig⟩
      refine ⟨raw,mem_annih.mpr (fun w hw=>?_ )⟩
      obtain ⟨P,d,rfl⟩ := mem_weightedBand.mp hw
      have act : weightedEval (reflectedClock A) (quadraticSeed A b) P∈annih (treeSpace A 6) := by
        rw [band]
        exact mem_weightedBand.mpr ⟨P,d,rfl⟩
      rw [row_apply,dotProduct_comm,←row_apply,mask_keeps_raw_pairing a P raw]
      exact mem_annih.mp act _ orig
    · rintro ⟨raw,known⟩
      refine ⟨raw,?_⟩
      rw [←annih_annih (treeSpace A 6)]
      apply mem_annih.mpr
      intro w hw
      rw [band] at hw
      obtain ⟨P,d,rfl⟩ := mem_weightedBand.mp hw
      have res : weightedEval (reflectedClock A) (sharpMaskedH A b a) P∈R :=
        mem_weightedBand.mpr ⟨P,d,rfl⟩
      rw [row_apply,dotProduct_comm,←row_apply,←mask_keeps_raw_pairing a P raw,
        row_apply,dotProduct_comm,←row_apply]
      exact mem_annih.mp known _ res
  rw [same,←rankR]
  exact finrank_ghost_restricted_annihilator rawR

#print axioms actual_raw_h_sites_eq_masked
#print axioms actual_sharp_masked_numerical_codim_four

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
