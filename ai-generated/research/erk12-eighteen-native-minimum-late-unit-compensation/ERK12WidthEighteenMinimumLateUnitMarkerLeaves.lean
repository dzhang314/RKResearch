module
public import ERK12WidthEighteenMinimumLateUnitCandidate
public import ERK12WidthEighteenMinimumLateUnitCompensation
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

structure MinimumLateUnitMarker (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (T : Fin 18→K) : Prop where
  actualSix : T∈treeSpace A 6
  originalLate : LateAt 12 T
  onlyUnit : ∀ i,nodes A i≠1→T i=0
  mass : row b T≠0

private theorem minimum_late_coordinate {i : Fin 18} (li : 12 ≤ i.val) :
    LateAt 12 (coordinate (K:=K) i) := by
  intro k kl
  have ne : k≠i := fun e=>(not_lt_of_ge li) (e ▸ kl)
  simp [coordinate,ne]

private theorem minimum_unit_coordinate {i : Fin 18} (ci : nodes A i=1) :
    ∀ k,nodes A k≠1→coordinate (K:=K) i k=0 := by
  intro k off
  have ne : k≠i := fun e=>off (e.symm ▸ ci)
  simp [coordinate,ne]

/-- The silent late living coordinate gives a true unit marker
whenever its amplitude differs from the terminal amplitude. -/
theorem actual_minimum_late_silent_unit_marker
    (ho : HasOrder 12 A b) {t i : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (P : MinimumProtectedAligned A b t)
    {u : Fin 18→K} (u5 : u∈zeroSpace A 5) (ut : u t≠0)
    (late : 12 ≤ i.val) (unit : nodes A i=1) (bi : b i≠0) (quiet : quadraticSeed A b i=0)
    (distinct : u i≠u t) :
    ∃ T : Fin 18→K,MinimumLateUnitMarker A b T := by
  let T := minimumUnitCompensate b u (coordinate i) t
  obtain ⟨grade,suffix,localized,mass⟩ := actual_minimum_late_unit_compensation ho last D F P u5 ut
    (minimum_late_coordinate late) (minimum_unit_coordinate unit)
    (by rw [row_coordinate]; exact quiet)
  change row b T=_ at mass
  rw [row_coordinate,row_coordinate,diag_apply] at mass
  have val : row b T=b t*b i*(u t-u i) := calc
    row b T = _ := mass
    _ = _ := by ring
  exact ⟨T,⟨grade,suffix,localized,val.symm ▸ mul_ne_zero (mul_ne_zero last.live bi)
    (sub_ne_zero.mpr (Ne.symm distinct))⟩⟩

/-- The original h-balanced repeated unit pair yields an actual
unit marker when its compensated mass numerator is nonzero.
No inversion of an original h or b entry appears here. -/
theorem actual_minimum_late_repeated_unit_marker
    (ho : HasOrder 12 A b) {t i j : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (P : MinimumProtectedAligned A b t)
    {u : Fin 18→K} (u5 : u∈zeroSpace A 5) (ut : u t≠0)
    (li : 12 ≤ i.val) (lj : 12 ≤ j.val) (ci : nodes A i=1) (cj : nodes A j=1)
    (wedge : quadraticSeed A b j*b i*(u t-u i)-quadraticSeed A b i*b j*(u t-u j)≠0) :
    ∃ T : Fin 18→K,MinimumLateUnitMarker A b T := by
  let h := quadraticSeed A b
  let v := h j•coordinate (K:=K) i-h i•coordinate j
  let T := minimumUnitCompensate b u v t
  have late : LateAt 12 v :=
    ((minimum_late_coordinate (K:=K) li).smul (h j)).sub ((minimum_late_coordinate (K:=K) lj).smul (h i))
  have unit (k : Fin 18) (off : nodes A k≠1) : v k=0 := by
    change h j*coordinate i k-h i*coordinate j k=0
    rw [minimum_unit_coordinate ci k off,minimum_unit_coordinate cj k off,mul_zero,mul_zero,sub_self]
  have hz : row h v=0 := by
    change row h (h j•coordinate (K:=K) i-h i•coordinate j)=0
    rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  obtain ⟨grade,suffix,localized,mass⟩ := actual_minimum_late_unit_compensation ho last D F P u5 ut late unit hz
  change row b T=_ at mass
  have val : row b T=b t*(h j*b i*(u t-u i)-h i*b j*(u t-u j)) := calc
    row b T = _ := mass
    _ = _ := by
      dsimp only [v]
      simp only [map_sub,map_smul,row_coordinate,diag_apply,smul_eq_mul]
      ring
  exact ⟨T,⟨grade,suffix,localized,val.symm ▸ mul_ne_zero last.live wedge⟩⟩

#print axioms actual_minimum_late_silent_unit_marker
#print axioms actual_minimum_late_repeated_unit_marker

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
