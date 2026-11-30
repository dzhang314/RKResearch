module
public import ERK12WidthEighteenAnchoredProjection
public import ERK12WidthEighteenFourBudgetSubtail
public import RKCert.ReviewedNative.ERK11BudgetFiveVisibleTap
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private def gradeSevenRetainedSpace (A : Matrix (Fin 18) (Fin 18) K)
    (S : Finset (Fin 18)) : Submodule K (Fin 18→K) where
  carrier := {v | v∈treeSpace A 7 ∧ ∀ i∉S,v i=0}
  zero_mem' := ⟨(treeSpace A 7).zero_mem,fun _ _=>rfl⟩
  add_mem' := by
    rintro u w ⟨uE,us⟩ ⟨wE,ws⟩
    exact ⟨(treeSpace A 7).add_mem uE wE,fun i off=>by simp [us i off,ws i off]⟩
  smul_mem' := by
    rintro k u ⟨uE,us⟩
    exact ⟨(treeSpace A 7).smul_mem k uE,fun i off=>by simp [us i off]⟩

/-- The visible grade-six top on a retained distinct clock tail
forces the fourth and third ordinary taps to vanish. The five
successor tests are on two genuine original grade-seven columns
and their linear span, not a submitted lower-width RK method. -/
theorem actual_sharp_distinct_tail_third_fourth_zero
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (gap : reflectedClock A (sharpSixEmbed C 1)≠reflectedClock A (sharpSixEmbed C 2))
    {v : Fin 18→K} (grade : v∈treeSpace A 6)
    (support : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0)
    (top : tap A b 5 v≠0) :
    tap A b 4 v=0 ∧ tap A b 3 v=0 := by
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let y := readPhysical e (reflectedClock A)
  let h := readPhysical e (quadraticSeed A b)
  let b' := readPhysical e b
  let v' := readPhysical e v
  let z := reflectedClock A cut
  let u := Q.project (mat A v)
  let w := Ymap A v-z•v
  let S := retainedAfter Q.kept cut
  have paid : ProtectedSixPaidTrace M b' y h v' ∧ ∀ k,tap M b' k v'=tap A b k v :=
    actual_sharp_six_paid_trace strict ho f6 Q C grade support
  obtain ⟨trace,tapSame⟩ := paid
  have vis : tap M b' 5 v'≠0 := by rwa [tapSame]
  have pGeom := raw_distinct_protected_five_geometric trace.strict vis trace.penH trace.endH gap
    trace.comm trace.hEarly trace.hComm
  rw [tapSame 4,tapSame 3,tapSame 5] at pGeom
  have early : LateAt cut.val v := by
    intro i hi
    apply support
    intro pi
    have ii : (cut:ℕ) ≤ (i:ℕ) := (mem_retainedAtOrAfter.mp pi).2
    omega
  have orig0 : mat A v (0:Fin 18)=0 :=
    (early.mat strict) 0 (by change (0:ℕ)<cut.val+1;omega)
  have uE : u∈treeSpace A 7 :=
    actual_sharp_anchored_projection_keeps_original_grade strict ho f6 Q (by decide)
      (mat_treeSpace A 6 grade) orig0
  have wE : w∈treeSpace A 7 :=
    (treeSpace A 7).sub_mem (Ymap_mem_tree grade)
      ((treeSpace A 7).smul_mem z (treeSpace_mono A (by decide) grade))
  have us (i : Fin 18) (off : i∉S) : u i=0 := by
    by_cases kept : i∈Q.kept
    · have le : i≤cut :=
        le_of_not_gt (fun late=>off (mem_retainedAfter.mpr ⟨kept,late⟩))
      apply Q.chronological
      intro j jLE
      have small : (j:ℕ)≤(cut:ℕ) := jLE.trans le
      exact (early.mat strict) j (by omega)
    · exact Q.support _ _ kept
  have ws (i : Fin 18) (off : i∉S) : w i=0 := by
    by_cases eq : i=cut
    · subst i
      change z*v cut-z*v cut=0
      exact sub_self _
    · have clear : i∉retainedAtOrAfter Q.kept cut := by
        intro yes
        obtain ⟨kept,le⟩ := mem_retainedAtOrAfter.mp yes
        exact off (mem_retainedAfter.mpr ⟨kept,lt_of_le_of_ne le (Ne.symm eq)⟩)
      change reflectedClock A i*v i-z*v i=0
      rw [support i clear,mul_zero,mul_zero,sub_self]
  let V := gradeSevenRetainedSpace A S
  let U : V := ⟨u,uE,us⟩
  let W : V := ⟨w,wE,ws⟩
  let T := (tap A b 4).comp V.subtype
  let P := (tap A b 3).comp V.subtype
  let R := (tap A b 2).comp V.subtype
  have UT : T U=tap A b 5 v := by
    change tap A b 4 u=tap A b 5 v
    rw [actual_sharp_anchored_projection_keeps_paid_tap strict ho f6 Q orig0 4 (by decide)]
    exact (tap_succ 4 v).symm
  have UP : P U=tap A b 4 v := by
    change tap A b 3 u=tap A b 4 v
    rw [actual_sharp_anchored_projection_keeps_paid_tap strict ho f6 Q orig0 3 (by decide)]
    exact (tap_succ 3 v).symm
  have WT : T W=(5:K)*tap A b 5 v-z*tap A b 4 v := by
    change tap A b 4 w=_
    simp only [w,map_sub,map_smul,smul_eq_mul]
    rw [tap_one_reflected_clock ho v grade (by decide)] <;> rfl
  have WP : P W=(4:K)*tap A b 4 v-z*tap A b 3 v := by
    change tap A b 3 w=_
    simp only [w,map_sub,map_smul,smul_eq_mul]
    rw [tap_one_reflected_clock ho v grade (by decide)] <;> rfl
  have wedge := lateFour_wedge T P R U (by rwa [UT])
    (y 1) (y 2) (1:K) one_ne_zero
    (fun eq=> (gap eq).elim)
    (fun _ a live=>actual_sharp_four_budget_subtail_geometric strict ho f6 Q C gap
      a.property.1 a.property.2 live) W
  rw [UP,UT,WP,WT] at wedge
  have product : tap A b 4 v*tap A b 5 v=0 := by linear_combination z*pGeom-wedge
  have zero := (mul_eq_zero.mp product).resolve_right top
  rw [zero,zero_pow (by decide : (2:ℕ)≠0)] at pGeom
  exact ⟨zero,(mul_eq_zero.mp pGeom.symm).resolve_right top⟩

#print axioms actual_sharp_distinct_tail_third_fourth_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
