module
public import ERK12WidthEighteenMinimumEntireRawDonorKernel
public import ERK12WidthEighteenMinimumNoDeadSource
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

omit [CharZero K] in
private theorem literal_origin_clock_zero (strict : ∀ i j,i≤j → A i j=0) :
    nodes A 0=0 := by
  simp [nodes,Matrix.mulVec,dotProduct,fun q=>strict 0 q (Fin.zero_le q)]

/-- At exactly eight internal zeros all original zero weights must
precede the third living nonzero label. A largest counterexample
would be a genuine pure quintic axis by the saturated read kernel;
its strict column only advances to living rows and would vanish,
which contradicts exact ordinary zero-column deletion at the floor. -/
theorem actual_entirely_raw_eight_all_zeros_before_third
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) {ix : Fin 3→Fin 18}
    (E : EarlyThreeLivingDonorRows A b ix)
    (eight : ((physicalZeroSites b).erase 0).card=8) :
    ∀ p,b p=0 → p < ix 2 := by
  classical
  have c0 := literal_origin_clock_zero strict
  have t0 : (0:Fin 18) < ix 2 :=
    lt_of_le_of_ne (Fin.zero_le _) (fun eq=>E.nonzero 2 ((congrArg (nodes A) eq).symm.trans c0))
  have kernel := actual_entirely_raw_eight_donor_kernel_exact strict ho raw E eight
  let S := (physicalZeroSites b).erase 0
  intro p bp
  by_contra! pLate
  have p0 : p≠0 := fun eq=>(not_le_of_gt t0) (eq ▸ pLate)
  have pIn : p∈S := Finset.mem_erase.mpr ⟨p0,mem_physicalZeroSites.mpr bp⟩
  let g := S.max' ⟨p,pIn⟩
  have gIn : g∈S := S.max'_mem _
  obtain ⟨g0,gRaw⟩ := Finset.mem_erase.mp gIn
  have gb : b g=0 := mem_physicalZeroSites.mp gRaw
  have gLate : ix 2 ≤ g := pLate.trans (S.le_max' p pIn)
  have after (i : Fin 18) (ig : g < i) : b i≠0 := by
    intro bi
    have i0 : i≠0 := ne_of_gt ((Fin.zero_le g).trans_lt ig)
    have hi : i∈S := Finset.mem_erase.mpr ⟨i0,mem_physicalZeroSites.mpr bi⟩
    exact (not_le_of_gt ig) (S.le_max' i hi)
  have masked : minimumInternalMaskWeights b g=0 := by simp [minimumInternalMaskWeights,g0,gb]
  let e := coordinate (K:=K) g
  let r : ghostSpace (minimumInternalMaskWeights b) := ⟨e,axis_in_ghostSpace masked⟩
  have cut : r∈LinearMap.ker (originalThreeLivingRawRead A b ix) := by
    apply LinearMap.mem_ker.mpr
    funext q
    change row (A (ix q)) e=0
    rw [show e=coordinate (K:=K) g by rfl,row_coordinate,
      strict _ _ ((E.beforeThird q).trans gLate)]
  rw [kernel] at cut
  have pure : e∈zeroSpace A 5 := cut
  have advance : mat A e∈ghostSpace b := raw (mat_zeroSpace_charZero A 5 pure)
  have dead : mat A e=0 := by
    funext i
    change mat A e i=0
    by_cases early : i ≤ g
    · change row (A i) e=0
      rw [show e=coordinate (K:=K) g by rfl,row_coordinate,strict _ _ early]
    · exact (mul_eq_zero.mp (mem_ghostSpace.mp advance i)).resolve_left
        (after i (lt_of_not_ge early))
  exact actual_width_eighteen_dead_raw_column_false strict ho g gb dead

/-- The third original nonzero living event has at least eleven
literal predecessors at exactly eight internal raw rows: the
eight raw coordinates, the true origin and the earlier two
distinct nonzero living readers. -/
theorem actual_entirely_raw_eight_third_living_index_floor
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) {ix : Fin 3→Fin 18}
    (E : EarlyThreeLivingDonorRows A b ix)
    (eight : ((physicalZeroSites b).erase 0).card=8) :
    (11:ℕ) ≤ (ix 2).val := by
  classical
  let S := (physicalZeroSites b).erase 0
  let U := insert 0 (insert (ix 0) (insert (ix 1) S))
  have c0 := literal_origin_clock_zero strict
  have origin (q : Fin 3) : (0:Fin 18)≠ix q :=
    fun eq=>E.nonzero q ((congrArg (nodes A) eq).symm.trans c0)
  have distinct (a z : Fin 3) (ne : a≠z) : ix a≠ix z :=
    fun eq=>ne (E.separate (congrArg (nodes A) eq))
  have first : ix 0 < ix 2 := lt_of_le_of_ne (E.beforeThird 0) (distinct _ _ (by decide))
  have second : ix 1 < ix 2 := lt_of_le_of_ne (E.beforeThird 1) (distinct _ _ (by decide))
  have zStart : (0:Fin 18) < ix 2 := lt_of_le_of_ne (Fin.zero_le _) (origin 2)
  have notRaw (q : Fin 3) : ix q∉S := fun h=>E.live q (mem_physicalZeroSites.mp (Finset.mem_erase.mp h).2)
  have noFirst : ix 0∉insert (ix 1) S := by simp [distinct 0 1 (by decide),notRaw]
  have noZero : (0:Fin 18)∉insert (ix 0) (insert (ix 1) S) := by simp [origin,S]
  have m : U.card=11 := by
    change (insert 0 (insert (ix 0) (insert (ix 1) S))).card=11
    rw [Finset.card_insert_of_notMem noZero,Finset.card_insert_of_notMem noFirst,
      Finset.card_insert_of_notMem (notRaw 1)]
    change ((physicalZeroSites b).erase 0).card+1+1+1=11
    omega
  have rawEarlier := actual_entirely_raw_eight_all_zeros_before_third strict ho raw E eight
  have sub : U⊆Finset.Iio (ix 2) := by
    intro i hi
    rw [Finset.mem_Iio]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact zStart
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact first
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact second
    exact rawEarlier i (mem_physicalZeroSites.mp (Finset.mem_erase.mp hi).2)
  have h := Finset.card_le_card sub
  rwa [m,Fin.card_Iio] at h

#print axioms actual_entirely_raw_eight_all_zeros_before_third
#print axioms actual_entirely_raw_eight_third_living_index_floor

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
