module

public import ERK12WidthEighteenNonalignedEigenPair
public import ERK12WidthEighteenAffineTerminalContacts
public import ERKLiteralOneTerminalUnaryGap

@[expose] public section

/-! # The actual noninvariant eigenrow is a literal terminal fold -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The measured literal final-copy graph and its exact ordinary
order-eleven and next unary discrepancy. The earlier representative
is a true physical stage; no clock-pool reduction is asserted. -/
structure EigenLiteralFrame (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (x : Fin 17) : Prop where
  exactRead : ∀ v∈treeSpace A 10, v (Fin.last 17)=v x.castSucc
  fullCopy : ∀ u, literalTerminalCopy x u∈treeSpace A 10
  sameClock : nodes A (Fin.last 17)=nodes A x.castSucc
  orderEleven : HasOrder 11 (prefixMatrix A (Nat.le_succ 17)) (literalTerminalFold x b)
  onlyUnary : HasOnlyUnaryDefect 12 (prefixMatrix A (Nat.le_succ 17)) (literalTerminalFold x b)
    (literalTerminalDiscrepancy A x) (b (Fin.last 17))
  prevKernel : literalTerminalDiscrepancy A x∈annih (treeSpace (prefixMatrix A (Nat.le_succ 17)) 9)
  exactResidual : ∀ v : Fin 18→K, row (firstSeed A b) v=
    firstSeed A b (Fin.last 17)*(v (Fin.last 17)-v x.castSucc)

/-- Without alignment, the measured eigenrow in the noninvariant
rank-two case is the contrast of a physical earlier row with the
actual last row. Both full original grade ten and ordinary
order eleven transport by its *literal* strict prefix, and the
size-twelve error is exactly the exhibited unary term. -/
theorem actual_width_eighteen_noninvariant_eigen_literal_frame
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    (escape : ¬(annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    {eig : K} (eigen : diag (nodes A) (firstSeed A b)=eig • firstSeed A b) :
    ∃ x : Fin 17, EigenLiteralFrame A b x := by
  classical
  let r := firstSeed A b
  let t := Fin.last 17
  have rt : r t≠0 := (actual_width_eighteen_nonalignable_terminal_contacts strict ho no).2.1
  have nonalign : r≠0 := fun h=>rt (congrFun h t)
  have rank := actual_minimum_nonaligned_clock_tight strict ho f6 nonalign
  have Yescape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1 := by
    rw [rank.backOne]
    intro sta
    apply escape
    rintro _ ⟨v,hv,rfl⟩
    have h : diag (nodes A) v=v-diag (reflectedClock A) v := by
      funext k
      simp only [diag_apply,Pi.sub_apply,reflectedClock,Pi.one_apply,sub_mul,one_mul]
      ring
    rw [h]
    exact (annih (treeSpace A 9)).sub_mem hv (sta (Submodule.mem_map_of_mem hv))
  have localized (i : Fin 18) (h : r i≠0) : nodes A i=eig := by
    have e := congrFun eigen i
    change nodes A i*r i=eig*r i at e
    exact mul_right_cancel₀ h e
  obtain ⟨i,j,early,_,ci,cj,_,sign,off,echo⟩ :=
    actual_minimum_nonaligned_one_clock_pair strict ho f6 nonalign Yescape eig localized
  have jt : j=t := by
    by_contra ne
    have noI : t≠i := by
      intro e
      have h : t<j := by rw [e]; exact early
      exact (not_lt_of_ge (Fin.le_last j)) h
    exact rt (off t noI (fun h=>ne h.symm))
  subst j
  let x : Fin 17 := ⟨i.val,by exact early⟩
  have xi : x.castSucc=i := Fin.ext rfl
  have copy (v : Fin 18→K) (hv : v∈treeSpace A 10) : v t=v x.castSucc := by rw [xi]; exact (echo v hv).symm
  have rform : r = r i • coordinate i+r t • coordinate t := by
    funext k
    have it : i≠t := ne_of_lt early
    by_cases hi : k=i
    · subst k
      simp [coordinate,it]
    · by_cases ht : k=t
      · subst k
        simp [coordinate,it.symm]
      · have zero : r k=0 := off k hi ht
        simp [coordinate,hi,ht,zero]
  have exactRead (v : Fin 18→K) : row r v=r t*(v t-v x.castSucc) := by
    have h : row r v=row v r := by simp only [row_apply,dotProduct_comm]
    rw [h]
    conv_lhs => rw [rform]
    have rsign : r i= -r t := sign
    rw [map_add,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,smul_eq_mul,rsign,xi]
    ring
  have cover (u : Fin 17→K) : literalTerminalCopy x u∈treeSpace A 10 := by
    apply actual_minimum_nonaligned_tree_ten_kernel strict ho f6 nonalign
    rw [exactRead,literalTerminalCopy_tail_apply,literalTerminalCopy_prefix_apply,sub_self,mul_zero]
  have clock : nodes A t=nodes A x.castSucc := by rw [xi]; exact cj.trans ci.symm
  have gap := literalTerminalFold_exact_unary_gap (p:=11) strict (by decide) ho x copy
  exact ⟨x,copy,cover,clock,gap.1,gap.2.1,gap.2.2,exactRead⟩

#print axioms actual_width_eighteen_noninvariant_eigen_literal_frame

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
