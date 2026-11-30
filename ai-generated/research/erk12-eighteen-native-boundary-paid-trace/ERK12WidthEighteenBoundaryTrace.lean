module
public import ERK12WidthEighteenSixSlice
public import ERK12RawProtectedCyclicCut

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem raw_commutator_scalar_expanded {s : ℕ}
    (A : Matrix (Fin s) (Fin s) K) (y v ell : Fin s→K) (q j : ℕ) :
    row ell ((mat A^q) (rawDiagonalCommutator A y (η A v j)))=
      row ell ((mat A^(q+1)) (diag y (η A v j)))-
      row ell ((mat A^q) (diag y (η A v (j+1))))-
      row ell (η A v (q+j+2)) := by
  simp only [rawDiagonalCommutator,map_sub,eta_step A v]
  have front (w : Fin s→K) : (mat A^q) (mat A w)=(mat A^(q+1)) w := by
    rw [pow_succ]
    rfl
  have back : (mat A^q) (η A v (j+1+1))=η A v (q+j+2) := by
    change (mat A^q) ((mat A^(j+1+1)) v)=(mat A^(q+j+2)) v
    rw [show q+j+2=q+(j+1+1) by omega,pow_add (mat A) q (j+1+1)]
    rfl
  rw [front,back]

/-- Precisely the finite linear reads used by the two-h-commutator
localized test. The supplied y need not be the row sums of the
matrix, and there is no phantom HasOrder premise on the slice. -/
structure ProtectedSixPaidTrace
    (M : Matrix (Fin 6) (Fin 6) K) (b y h v : Fin 6→K) : Prop where
  strict : ∀ i j,i≤j → M i j=0
  penH : h 4≠0
  endH : h 5=0
  clock : ∀ j q,j+q+1≤5 →
    tap M b q (diag y (η M v j))=((q+1:ℕ):K)*tap M b (q+j+1) v
  comm : ∀ j q,j+q+2≤5 →
    tap M b q (rawDiagonalCommutator M y (η M v j))=0
  hEarly : ∀ j ≤ 3,row h (η M v j)=0
  hComm : ∀ j ≤ 1,row h (rawDiagonalCommutator M y (η M v j))=0

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- True original strict order-twelve ingress to every scalar trace
needed for the retained nonendpoint detector. The h readings end
at original grade nine; ordinary taps pay the exact grade plus
word size. All coefficient arrays used in the trace are the
literal old coefficients at the measured original ordinals. -/
theorem actual_sharp_six_paid_trace
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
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
  have prot := actual_sharp_protected_successors_native strict ho f6
  obtain ⟨ep,el⟩ := actual_sharp_six_embed_protected prot C
  have penH : h 4≠0 := by change H (e 4)≠0; rw [ep]; exact prot.penHLive
  have endH : h 5=0 := by change H (e 5)=0; rw [el]; exact prot.lastH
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
    exact actual_sharp_h_payment strict ho f6 (6+j) (by omega) (liftGrade j)
  · intro j fee
    have read := commRead H Q.preserves_h_row 0 j
    simp only [pow_zero,one_apply_eq_self] at read
    change row (readPhysical e H) (rawDiagonalCommutator M y (η M w j))=0
    rw [read]
    exact actual_sharp_h_payment strict ho f6 (6+j+2) (by omega)
      (clockCommutator_mem_tree (liftGrade j))

#print axioms raw_commutator_scalar_expanded
#print axioms actual_sharp_six_paid_trace

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
