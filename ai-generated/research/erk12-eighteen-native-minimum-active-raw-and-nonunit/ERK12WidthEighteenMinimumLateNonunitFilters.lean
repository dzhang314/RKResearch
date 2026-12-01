module
public import ERKNativeLiteralSixFourthTap
public import ERK12WidthEighteenMinimumProtectedAligned
public import ERK12WidthEighteenMinimumOffUnitDistinct
public import ERK12WidthEighteenNoLocalizedTail
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial ERK11PaidPrefix ERK11BudgetFive
open RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem late_coordinate_at_twelve {i : Fin 18} (late : 12 ≤ i.val) :
    LateAt 12 (coordinate (K:=K) i) := by
  classical
  intro j early
  have ne : j≠i := by
    intro same
    have v : j.val < 12 := early
    rw [same] at v
    exact (not_lt_of_ge late) v
  simp [coordinate,ne]

private theorem coordinate_local_clock {i j : Fin 18}
    (live : coordinate (K:=K) i j≠0) : j=i := by
  classical
  by_contra no
  exact live (by simp [coordinate,no])

/-- Original E6 and the ordinary fourth-tap theorem exclude any
nonunit scalar read of nonzero mass on the literal final six rows.
This does not assume sharp f6=7 or any order for a suffix. -/
theorem actual_minimum_late_nonunit_mass_false
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (P : MinimumProtectedAligned A b t)
    {v : Fin 18→K} (grade : v∈treeSpace A 6) (late : LateAt 12 v)
    {a : K} (off : a≠0) (loc : ∀ i,v i ≠ 0 → reflectedClock A i=a)
    (mass : row b v≠0) : False := by
  have z := actual_penultimate_zero_on_literal_six (n:=12) strict ho
    (by decide : 6+6≤12) P.lastLive grade late
  have test := actual_sharp_localized_tap_model ho grade loc 4 (by decide)
  rw [test] at z
  have den : ((4:ℕ).factorial:K)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (div_ne_zero (mul_ne_zero mass (pow_ne_zero _ off)) den) z

/-- A literal late living nonunit score cannot have h=0. The
uncompensated coordinate itself is a paid E6 input there. -/
theorem actual_minimum_late_living_nonunit_h_ne_zero
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (P : MinimumProtectedAligned A b t)
    (F : MinimumDelayedVisibleGrowth A b t) {i : Fin 18}
    (late : 12 ≤ i.val) (live : b i≠0) (off : nodes A i≠1) :
    quadraticSeed A b i≠0 := by
  intro hz
  have paid : coordinate (K:=K) i∈treeSpace A 6 := by
    rw [←annih_annih (treeSpace A 6),F.annihSplit]
    apply mem_annih.mpr
    intro q hq
    obtain ⟨H,hH,L,hL,rfl⟩ := Submodule.mem_sup.mp hq
    rw [row_apply,dotProduct_comm,←row_apply,row_coordinate,Pi.add_apply,F.weightedUnit L hL i off]
    obtain ⟨Q,_,rfl⟩ := mem_weightedBand.mp hH
    rw [weightedEval_apply,hz,mul_zero,add_zero]
  have mass : row b (coordinate (K:=K) i)≠0 := by rwa [row_coordinate]
  have yn : reflectedClock A i≠0 := fun z=>off (sub_eq_zero.mp z).symm
  exact actual_minimum_late_nonunit_mass_false strict ho P paid (late_coordinate_at_twelve late)
    yn (fun j nonzero=>by rw [coordinate_local_clock nonzero]) mass

/-- A same-clock living/raw pair on late nonunit rows does not
survive once its two original h reads are active. The localized
balanced vector has a single true nonzero ordinary-weight term. -/
theorem actual_minimum_late_nonunit_mixed_pair_false
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (P : MinimumProtectedAligned A b t)
    (F : MinimumDelayedVisibleGrowth A b t) {i j : Fin 18}
    (li : 12 ≤ i.val) (lj : 12 ≤ j.val) (bi : b i≠0) (bj : b j=0)
    (off : nodes A i≠1) (same : nodes A i=nodes A j)
    (hj : quadraticSeed A b j≠0) : False := by
  let h := quadraticSeed A b
  let y := reflectedClock A
  let v := h j•coordinate (K:=K) i-h i•coordinate j
  have jOff : nodes A j≠1 := fun eq=>off (same.trans eq)
  have yy : y i=y j := by
    change (1:K)-nodes A i=1-nodes A j
    rw [same]
  have vLate : LateAt 12 v :=
    ((late_coordinate_at_twelve (K:=K) li).smul (h j)).sub
      ((late_coordinate_at_twelve (K:=K) lj).smul (h i))
  have paid : v∈treeSpace A 6 := by
    rw [←annih_annih (treeSpace A 6),F.annihSplit]
    apply mem_annih.mpr
    intro z hz
    obtain ⟨H,hH,L,hL,rfl⟩ := Submodule.mem_sup.mp hz
    rw [row_apply,dotProduct_comm,←row_apply]
    change row (H+L) (h j•coordinate (K:=K) i-h i•coordinate j)=0
    rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,Pi.add_apply,
      Pi.add_apply,F.weightedUnit L hL i off,F.weightedUnit L hL j jOff,add_zero,add_zero]
    obtain ⟨Q,_,rfl⟩ := mem_weightedBand.mp hH
    change h j*weightedEval y h Q i-h i*weightedEval y h Q j=0
    rw [weightedEval_apply,weightedEval_apply,yy]
    ring
  have mass : row b v≠0 := by
    change row b (h j•coordinate (K:=K) i-h i•coordinate j)≠0
    rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,bj,smul_zero,sub_zero,smul_eq_mul]
    exact mul_ne_zero hj bi
  have loc (k : Fin 18) (nz : v k≠0) : y k=y i := by
    by_cases ki : k=i
    · rw [ki]
    · by_cases kj : k=j
      · rw [kj,yy]
      · have a : coordinate (K:=K) i k=0 := not_ne_iff.mp fun z=>ki (coordinate_local_clock z)
        have d : coordinate (K:=K) j k=0 := not_ne_iff.mp fun z=>kj (coordinate_local_clock z)
        exact (nz (by simp [v,Pi.sub_apply,Pi.smul_apply,a,d])).elim
  have yn : y i≠0 := fun z=>off (sub_eq_zero.mp z).symm
  exact actual_minimum_late_nonunit_mass_false strict ho P paid vLate yn loc mass

#print axioms actual_minimum_late_nonunit_mass_false
#print axioms actual_minimum_late_living_nonunit_h_ne_zero
#print axioms actual_minimum_late_nonunit_mixed_pair_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
