module
public import ERK12WidthEighteenBoundaryTrace

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- On an original anchored column, the full exact retraction
difference is genuine F6: it is raw and has no original h marks.
This is an original grade statement, not ordinary order of a fold. -/
theorem actual_sharp_anchored_projection_difference_pure
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) (v : Fin 18→K) (anchor : v 0=0) :
    Q.project v-v∈zeroSpace A 6 := by
  let d := Q.project v-v
  have b0 : d∈ghostSpace b := by
    change diag b (Q.project v-v)=0
    rw [map_sub,Q.weight,sub_self]
  have q0 : Q.project v 0=0 := by
    apply Q.chronological
    intro i earlier
    have eq : i=0 := le_antisymm earlier (Fin.zero_le i)
    rwa [eq]
  refine (actual_sharp_anchored_H6_iff_h_marks strict ho f6 b0).mpr ⟨?_,?_⟩
  · change Q.project v 0-v 0=0
    rw [q0,anchor,sub_self]
  · intro k
    change row (reflectedHMark A b k.val) (Q.project v-v)=0
    rw [map_sub,sharp_h_mark_eq_clockMoment,sharp_h_mark_eq_clockMoment,
      Q.preserves_h_clockMoment,sub_self]

/-- Every anchored true original grade at least six survives this
projection. It is precisely original pure difference that permits
the conclusion, rather than unverified product preservation. -/
theorem actual_sharp_anchored_projection_keeps_original_grade
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {v : Fin 18→K} {g : ℕ}
    (size : 6≤g) (grade : v∈treeSpace A g) (anchor : v 0=0) :
    Q.project v∈treeSpace A g := by
  have proper : Q.project v-v∈treeSpace A g :=
    treeSpace_mono A size (zeroSpace_le_treeSpace A 6
      (actual_sharp_anchored_projection_difference_pure strict ho f6 Q v anchor))
  have row := (treeSpace A g).add_mem proper grade
  rwa [sub_add_cancel] at row

theorem actual_sharp_anchored_projection_keeps_paid_tap
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {v : Fin 18→K} (anchor : v 0=0)
    (k : ℕ) (size : k≤5) :
    tap A b k (Q.project v)=tap A b k v := by
  have paid := tap_zeroSpace ho (m:=k) (j:=6) (by omega)
    (actual_sharp_anchored_projection_difference_pure strict ho f6 Q v anchor)
  change tap A b k (Q.project v-v)=0 at paid
  rw [map_sub,sub_eq_zero] at paid
  exact paid

#print axioms actual_sharp_anchored_projection_difference_pure
#print axioms actual_sharp_anchored_projection_keeps_original_grade
#print axioms actual_sharp_anchored_projection_keeps_paid_tap

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
