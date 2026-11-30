module
public import ERK12WidthEighteenFiveSubtailGeometry
public import ERK12WidthEighteenBoundaryTrace
public import ERK12RawDistinctVisibleGeometry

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
theorem actual_sharp_four_budget_subtail_geometric
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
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
  have prot := actual_sharp_protected_successors_native strict ho f6
  obtain ⟨ep,el⟩ := actual_sharp_five_successor_protected prot C
  have hPen : h 3≠0 := by change H (e 3)≠0; rw [ep]; exact prot.penHLive
  have hLast : h 4=0 := by change H (e 4)=0; rw [el]; exact prot.lastH
  have comm (q : ℕ) (pay : q≤2) :
      tap M wgt q (rawDiagonalCommutator M y (η M w 0))=0 := by
    change row wgt ((mat M^q) (rawDiagonalCommutator M y (η M w 0)))=0
    rw [commRead b Q.preserves_b_row q 0]
    exact tap_clock_commutator ho (k:=q) (g:=7+0) (pow_mem_tree 7 0 grade) (by omega)
  have hEarly (j : ℕ) (paid : j≤2) : row h (η M w j)=0 := by
    change row (readPhysical e H) (η M w j)=0
    rw [powRead H Q.preserves_h_row j]
    exact actual_sharp_h_payment strict ho f6 (7+j) (by omega) (pow_mem_tree 7 j grade)
  have hD : row h (rawDiagonalCommutator M y (η M w 0))=0 := by
    have eq := commRead H Q.preserves_h_row 0 0
    simp only [pow_zero,one_apply_eq_self] at eq
    change row (readPhysical e H) (rawDiagonalCommutator M y (η M w 0))=0
    rw [eq]
    exact actual_sharp_h_payment strict ho f6 9 (by decide)
      (clockCommutator_mem_tree (pow_mem_tree 7 0 grade))
  have top : tap M wgt 4 w≠0 := by rwa [tapRead]
  have geometry := raw_distinct_protected_four_geometric (A:=M) (b:=wgt) (y:=y) (h:=h) (v:=w)
    (physicalSliceMatrix_strict e (Q.reduced_strict strict)) top
    hPen hLast gap comm hEarly hD
  rwa [tapRead 3,tapRead 2,tapRead 4] at geometry

#print axioms actual_sharp_four_budget_subtail_geometric

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
