module

public import ERK12WidthEighteenBoundaryTrace
public import ERK12WidthEighteenMinimumProtectedAligned

@[expose] public section

/-! # Genuine six-slot paid traces at the original delayed minimum -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}
variable {Q : SharpPaidRetraction A b} {cut : Fin 18}

/-- Since both protected living rows survived the paid retraction,
they are the last two actual retained rows and occupy ordinals 4 and 5. -/
theorem minimum_retained_six_embed_protected
    {t : Fin 18} (prot : MinimumProtectedAligned A b t) (C : SharpRetainedCut Q.kept cut) :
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

/-- All paid six-slot trace identities are transfer identities for
the original grade-six column. The minimum model supplies protected
terminal rows without any sharp-rank or growing-visible premise. -/
theorem actual_minimum_retained_six_paid_trace
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (grade : v∈treeSpace A 6)
    (support : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    ProtectedSixPaidTrace M (readPhysical e b) (readPhysical e (reflectedClock A))
      (readPhysical e (quadraticSeed A b)) (readPhysical e v) ∧
      ∀ k,tap M (readPhysical e b) k (readPhysical e v)=tap A b k v := by
  dsimp only
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let Y := reflectedClock A
  let H := quadraticSeed A b
  let w := readPhysical e v
  let y := readPhysical e Y
  let h := readPhysical e H
  let wgt := readPhysical e b
  change ProtectedSixPaidTrace M wgt y h w ∧ _
  have same : sliceSlots e=retainedAtOrAfter Q.kept cut := sharpSixEmbed_exact C
  have sources : ∀ i∉sliceSlots e,v i=0 := by rw [same];exact support
  have powRead (ell : Fin 18→K) (keep : ∀ x,row ell (Q.project x)=row ell x) (j : ℕ) :
      row (readPhysical e ell) (η M w j)=row ell (η A v j) := by
    have rr := Q.tail_paid_scalar strict cut e same ell keep (List.replicate j true) sources
    simpa only [paidStageWord_advances] using rr
  have clockRead (ell : Fin 18→K) (keep : ∀ x,row ell (Q.project x)=row ell x) (q j : ℕ) :
      row (readPhysical e ell) ((mat M^q) (diag y (η M w j)))=
      row ell ((mat A^q) (diag Y (η A v j))) := by
    have rr := Q.tail_paid_scalar strict cut e same ell keep
      (List.replicate q true ++ [false] ++ List.replicate j true) sources
    simpa only [paidStageWord_one_clock] using rr
  have commRead (ell : Fin 18→K) (keep : ∀ x,row ell (Q.project x)=row ell x) (q j : ℕ) :
      row (readPhysical e ell) ((mat M^q) (rawDiagonalCommutator M y (η M w j)))=
      row ell ((mat A^q) (rawDiagonalCommutator A Y (η A v j))) := by
    rw [raw_commutator_scalar_expanded,raw_commutator_scalar_expanded,
      clockRead ell keep (q+1) j,clockRead ell keep q (j+1),powRead ell keep (q+j+2)]
  have tapRead (k : ℕ) : tap M wgt k w=tap A b k v := powRead b Q.preserves_b_row k
  have liftGrade (j : ℕ) : η A v j∈treeSpace A (6+j) := pow_mem_tree 6 j grade
  obtain ⟨ep,el⟩ := minimum_retained_six_embed_protected prot C
  have penH : h 4≠0 := by change H (e 4)≠0; rw [ep]; exact prot.penHLive
  have endH : h 5=0 := by change H (e 5)=0; rw [el]; exact prot.terminalH
  refine ⟨⟨physicalSliceMatrix_strict e (Q.reduced_strict strict),penH,endH,?_,?_,?_,?_⟩,tapRead⟩
  · intro j q fee
    change row wgt ((mat M^q) (diag y (η M w j)))=_
    rw [clockRead b Q.preserves_b_row q j,tapRead]
    have c := tap_one_reflected_clock ho (k:=q) (j:=6+j) (η A v j) (liftGrade j) (by omega)
    rw [tap_then_pow,show q+1+j=q+j+1 by omega] at c
    change row b ((mat A^q) (diag Y (η A v j)))= _ at c
    exact c
  · intro j q fee
    change row wgt ((mat M^q) (rawDiagonalCommutator M y (η M w j)))=0
    rw [commRead b Q.preserves_b_row q j]
    exact tap_clock_commutator ho (k:=q) (g:=6+j) (liftGrade j) (by omega)
  · intro j fee
    change row (readPhysical e H) (η M w j)=0
    rw [powRead H Q.preserves_h_row j]
    exact mem_annih.mp (reflectedStageRow_annih ho (6+j) 1 (by omega)) _ (liftGrade j)
  · intro j fee
    have read := commRead H Q.preserves_h_row 0 j
    simp only [pow_zero,one_apply_eq_self] at read
    change row (readPhysical e H) (rawDiagonalCommutator M y (η M w j))=0
    rw [read]
    exact mem_annih.mp (reflectedStageRow_annih ho (6+j+2) 1 (by omega)) _
      (clockCommutator_mem_tree (liftGrade j))

#print axioms minimum_retained_six_embed_protected
#print axioms actual_minimum_retained_six_paid_trace

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
