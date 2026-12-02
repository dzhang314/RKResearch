module

public import ERKLinearTailAdvancePointwise
public import ERK12WidthEighteenLinearTailPaid
public import ERKAffineGraphClock
public import ERKAffinePrefixTreeImage

@[expose] public section

/-! # Exact raw affine advance and paid grade-eight kernel before any moment fit -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

/-- The raw affine graph parameters refer to actual physical columns. None of
these statements needs either measured moment or a repaired nonunary condition. -/
structure AffineUnrepairedKernel (A : Matrix (Fin 18) (Fin 18) K)
    (P T : Fin 16→K) : Prop where
  discrepancyNonzero : linearTailPenultAdvance A P≠0
  graphNine : ∀ u, linearTailCopy P T u∈treeSpace A 9
  graphEight : ∀ u, row (linearTailPenultAdvance A P) u=0 ↔ linearTailCopy P T u∈treeSpace A 8
  rawAdvance : ∀ u, mat A (linearTailCopy P T u)=
    linearTailCopy P T (mat (prefixMatrix A (pairPrefixBound 16)) u) ↔
      row (linearTailPenultAdvance A P) u=0

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The exact affine grade-nine readback cannot have zero next unary
advance: if it did, the true grade-nine room would be stable under
both the clock map and the stage matrix, contradicting measured
backward rank growth. Thus its original grade-eight subspace is the
kernel of this one nonzero raw discrepancy. -/
theorem actual_width_eighteen_affine_unrepaired_kernel
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    (a d : Fin 16) (θ : K) (choice : Fin 16⊕K)
    (sameClock : nodes A (pairIn a)=nodes A (pairIn d))
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v) :
    AffineUnrepairedKernel A (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice) := by
  classical
  let hk := pairPrefixBound 16
  let F : (Fin 18→K) →ₗ[K] (Fin 16→K) := prefixRestrict hk
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let S := linearTailCopy P T
  let B := prefixMatrix A hk
  let η := linearTailPenultAdvance A P
  let E := treeSpace A 9
  let V := (treeSpace A 8).map F
  have copy (v : Fin 18→K) (hv : v∈E) : S (F v)=v := graph _ hv
  have restrictCopy (u : Fin 16→K) : F (S u)=u := prefix_restrict_linearTailCopy P T u
  obtain ⟨Q,qRead⟩ := actual_width_eighteen_ninth_prefix_free floor strict ho f6 no
  have all (u : Fin 16→K) : S u∈E := by
    let v := Q.symm u
    have t : F v.val=u := by
      funext i
      exact (qRead v i).symm.trans (congrFun (Q.apply_symm_apply _) i)
    rw [←t,copy _ v.property]
    exact v.property
  have r := actual_width_eighteen_nonalignable_terminal_contacts strict ho no
  have already := actual_width_eighteen_linear_tail_paid floor strict ho f6 no P T graph
  have next (u : Fin 16→K) : mat A (S u)=S (mat B u) ↔ row η u=0 :=
    linearTail_advance_exact_iff strict P T (firstSeed A b) r.2.1 already.firstFold already.advanceFold u
  have aligned : firstSeed A b≠0 := fun z=>no ⟨A,b,strict,ho,z⟩
  have measured := actual_minimum_nonaligned_clock_tight strict ho f6 aligned
  have marker : S (F (nodes A))=nodes A := by
    have t := Φ_mem_treeSpace A (.leaf ◂ .leaf) (j:=9) (by decide)
    exact copy _ (by simpa only [Φ,one_mul] using t)
  have clockInv : E≤E.comap (diag (reflectedClock A)) := by
    intro v hv
    let u := F v
    have e := affine_tail_copy_diag_transport a d θ choice (nodes A) sameClock marker
      (fun x=>(1:K)-x) u
    change S (diag (fun i=>(1:K)-nodes A (pairIn i)) u)=diag (reflectedClock A) (S (F v)) at e
    rw [copy _ hv] at e
    change diag (reflectedClock A) v∈E
    rw [←e]
    exact all _
  have en : η≠0 := by
    intro zero
    have advanceInv : E≤E.comap (mat A) := by
      intro v hv
      have z : row η (F v)=0 := by rw [zero]; simp only [row_apply,zero_dotProduct]
      have e := (next (F v)).mpr z
      rw [copy _ hv] at e
      change mat A v∈E
      rw [e]
      exact all _
    have hA : (back A b 1).map (mat A.transpose)≤back A b 1 := by
      rw [measured.backOne]
      exact annih_map_transpose advanceInv
    have hC : (back A b 1).map (diag (reflectedClock A))≤back A b 1 := by
      rw [measured.backOne]
      exact annih_map_diag clockInv
    have credit : pairCredit A b 1≤back A b 1 := adjointFlag_credit (pairCredit A b) 0
    have cap : back A b 2≤back A b 1 := by
      change back A b 1 ⊔ (back A b 1).map (mat A.transpose) ⊔
        (back A b 1).map (diag (reflectedClock A)) ⊔ pairCredit A b 1≤back A b 1
      exact sup_le (sup_le (sup_le le_rfl hA) hC) credit
    have gain := back_finrank strict ho 2 (by decide)
    rw [first_dim_one aligned] at gain
    have rel := Submodule.finrank_mono cap
    have rank := finrank_annih E
    rw [Fintype.card_fin,←measured.backOne] at rank
    change WidthTreeRank A 9+finrank K (back A b 1)=18 at rank
    rw [measured.rankNine] at rank
    omega
  have oldPay : η∈annih V := by
    apply mem_annih.mpr
    rintro _ ⟨v,hv,rfl⟩
    have v9 : v∈E := treeSpace_mono A (by decide : 8≤9) hv
    have Av : mat A v∈E := mat_treeSpace A 8 hv
    have q : F (mat A v)=mat B (F v) := calc
      _ = F (mat A (S (F v))) := congrArg (fun v=>F (mat A v)) (copy _ v9).symm
      _ = _ := linearTail_mat_prefix strict P T (F v)
    have e := copy _ Av
    rw [q] at e
    apply (next _).mp
    rw [copy _ v9,e]
  have dimV : finrank K V=15 := by
    change finrank K ((treeSpace A 8).map F)=15
    rw [finrank_image_of_exact_readback _ F S (fun v hv=>copy _ (treeSpace_mono A (by decide : 8≤9) hv))]
    exact measured.rankEight
  have dimD : finrank K (annih V)=1 := by
    have h := finrank_annih V
    rw [dimV,Fintype.card_fin] at h
    omega
  have exactD : annih V=K∙η := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr oldPay)
    rw [dimD,finrank_span_singleton en]
  refine ⟨en,all,?_,next⟩
  intro u
  constructor
  · intro zero
    have inc : u∈V := by
      rw [←annih_annih V]
      apply mem_annih.mpr
      intro q hq
      rw [exactD] at hq
      obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hq
      rw [row_apply,dotProduct_comm,smul_dotProduct,←row_apply,zero,smul_zero]
    obtain ⟨v,hv,rfl⟩ := inc
    change S (F v)∈treeSpace A 8
    rw [copy _ (treeSpace_mono A (by decide : 8≤9) hv)]
    exact hv
  · intro hv
    have inc : u∈V := ⟨S u,hv,restrictCopy u⟩
    exact mem_annih.mp oldPay _ inc

#print axioms actual_width_eighteen_affine_unrepaired_kernel

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
