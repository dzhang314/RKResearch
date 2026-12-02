module
public import ERK12WidthEighteenFiveSubtailGeometry
public import ERK12WidthEighteenMinimumRetainedPaidTrace
public import ERK12RawDistinctVisibleGeometry
public import ERK12WidthEighteenAlignedStableSevenRetraction
public import RKCert.ReviewedNative.ERK11BudgetFiveVisibleTap
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Top-visible ordinary budget four on the genuine retained
five-slot successor slice, from *original* E7. A single protected
h-commutator read is enough because its first gap is distinct. -/
theorem actual_minimum_retained_four_budget_subtail_geometric
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (gap : reflectedClock A (sharpSixEmbed C 1)≠reflectedClock A (sharpSixEmbed C 2))
    {v : Fin 18→K} (grade : v∈treeSpace A 7)
    (support : ∀ i∉retainedAfter Q.kept cut,v i=0)
    (vis : tap A b 4 v≠0) :
    (tap A b 3 v)^2=tap A b 2 v*tap A b 4 v := by
  let e := sharpFiveSuccessorEmbed C
  let r := sharpSixEmbed C 1
  let M := physicalSliceMatrix e Q.reduced
  let Y := reflectedClock A
  let H := quadraticSeed A b
  let w := readPhysical e v
  let y := readPhysical e Y
  let h := readPhysical e H
  let wgt := readPhysical e b
  have five : sliceSlots e=retainedAtOrAfter Q.kept r := sharpFiveSuccessorEmbed_exact C
  have src : ∀ i∉sliceSlots e,v i=0 := by
    rw [sharpFiveSuccessorEmbed_after C]
    exact support
  have powRead (ell : Fin 18→K) (keep : ∀ x,row ell (Q.project x)=row ell x) (j : ℕ) :
      row (readPhysical e ell) (η M w j)=row ell (η A v j) := by
    have rr := Q.tail_paid_scalar strict r e five ell keep (List.replicate j true) src
    simpa only [paidStageWord_advances] using rr
  have clockRead (ell : Fin 18→K) (keep : ∀ x,row ell (Q.project x)=row ell x) (q j : ℕ) :
      row (readPhysical e ell) ((mat M^q) (diag y (η M w j)))=
      row ell ((mat A^q) (diag Y (η A v j))) := by
    have rr := Q.tail_paid_scalar strict r e five ell keep
      (List.replicate q true ++ [false] ++ List.replicate j true) src
    simpa only [paidStageWord_one_clock] using rr
  have commRead (ell : Fin 18→K) (keep : ∀ x,row ell (Q.project x)=row ell x) (q j : ℕ) :
      row (readPhysical e ell) ((mat M^q) (rawDiagonalCommutator M y (η M w j)))=
      row ell ((mat A^q) (rawDiagonalCommutator A Y (η A v j))) := by
    rw [raw_commutator_scalar_expanded,raw_commutator_scalar_expanded,
      clockRead ell keep (q+1) j,clockRead ell keep q (j+1),powRead ell keep (q+j+2)]
  have tapRead (k : ℕ) : tap M wgt k w=tap A b k v := powRead b Q.preserves_b_row k
  have both : e 3=penultimate18 ∧ e 4=Fin.last 17 := minimum_retained_six_embed_protected prot C
  obtain ⟨ep,el⟩ := both
  have hPen : h 3≠0 := by change H (e 3)≠0; rw [ep]; exact prot.penHLive
  have hLast : h 4=0 := by change H (e 4)=0; rw [el]; exact prot.terminalH
  have comm (q : ℕ) (pay : q≤2) :
      tap M wgt q (rawDiagonalCommutator M y (η M w 0))=0 := by
    change row wgt ((mat M^q) (rawDiagonalCommutator M y (η M w 0)))=0
    rw [commRead b Q.preserves_b_row q 0]
    exact tap_clock_commutator ho (k:=q) (g:=7+0) (pow_mem_tree 7 0 grade) (by omega)
  have hEarly (j : ℕ) (paid : j≤2) : row h (η M w j)=0 := by
    change row (readPhysical e H) (η M w j)=0
    rw [powRead H Q.preserves_h_row j]
    exact mem_annih.mp (reflectedStageRow_annih ho (7+j) 1 (by omega)) _ (pow_mem_tree 7 j grade)
  have hD : row h (rawDiagonalCommutator M y (η M w 0))=0 := by
    have eq := commRead H Q.preserves_h_row 0 0
    simp only [pow_zero,one_apply_eq_self] at eq
    change row (readPhysical e H) (rawDiagonalCommutator M y (η M w 0))=0
    rw [eq]
    exact mem_annih.mp (reflectedStageRow_annih ho 9 1 (by decide)) _
      (clockCommutator_mem_tree (pow_mem_tree 7 0 grade))
  have top : tap M wgt 4 w≠0 := by rwa [tapRead]
  have geometry := raw_distinct_protected_four_geometric (A:=M) (b:=wgt) (y:=y) (h:=h) (v:=w)
    (physicalSliceMatrix_strict e (Q.reduced_strict strict)) top
    hPen hLast gap comm hEarly hD
  rwa [tapRead 3,tapRead 2,tapRead 4] at geometry

private def minGradeSevenRetainedSpace (A : Matrix (Fin 18) (Fin 18) K)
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
theorem actual_minimum_retained_distinct_tail_third_fourth_zero
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (ker : StableSevenRetractionKernel Q)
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
    actual_minimum_retained_six_paid_trace strict ho prot Q C grade support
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
  have uE : u∈treeSpace A 7 := by
    apply (paid_retraction_membership_iff (Q:=Q) (E:=treeSpace A 7) ?_ (mat A v)).mpr
    · exact mat_treeSpace A 6 grade
    · intro x hx
      exact zeroSpace_le_treeSpace A 7
        (zeroSpace_mono A (by decide : 5≤7) (Submodule.mem_inf.mp (ker x hx)).1)
  have preserved (k : ℕ) (pay : k+5+1 ≤ 12) : tap A b k u=tap A b k (mat A v) := by
    have deleted : u-mat A v ∈ zeroSpace A 5 :=
      (Submodule.mem_inf.mp (ker _ (by
        change Q.project (Q.project (mat A v)-mat A v)=0
        rw [map_sub,Q.idempotent,sub_self]))).1
    have gone := LinearMap.mem_ker.mp (tap_zeroSpace ho pay deleted)
    rw [map_sub,sub_eq_zero] at gone
    exact gone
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
  let V := minGradeSevenRetainedSpace A S
  let U : V := ⟨u,uE,us⟩
  let W : V := ⟨w,wE,ws⟩
  let T := (tap A b 4).comp V.subtype
  let P := (tap A b 3).comp V.subtype
  let R := (tap A b 2).comp V.subtype
  have UT : T U=tap A b 5 v := by
    change tap A b 4 u=tap A b 5 v
    rw [preserved 4 (by decide)]
    exact (tap_succ 4 v).symm
  have UP : P U=tap A b 4 v := by
    change tap A b 3 u=tap A b 4 v
    rw [preserved 3 (by decide)]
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
    (fun _ a live=>actual_minimum_retained_four_budget_subtail_geometric strict ho prot Q C gap
      a.property.1 a.property.2 live) W
  rw [UP,UT,WP,WT] at wedge
  have product : tap A b 4 v*tap A b 5 v=0 := by linear_combination z*pGeom-wedge
  have zero := (mul_eq_zero.mp product).resolve_right top
  rw [zero,zero_pow (by decide : (2:ℕ)≠0)] at pGeom
  exact ⟨zero,(mul_eq_zero.mp pGeom.symm).resolve_right top⟩

#print axioms actual_minimum_retained_four_budget_subtail_geometric
#print axioms actual_minimum_retained_distinct_tail_third_fourth_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
