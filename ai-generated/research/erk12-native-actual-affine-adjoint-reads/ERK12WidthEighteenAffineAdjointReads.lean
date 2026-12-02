module

public import ERKAffineGraphClock
public import ERKLinearTailAdvance
public import ERK12WidthEighteenLinearTailPaid

@[expose] public section

/-! # The first reflected row and all paid grade-eight reads on the affine graph -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

private theorem weighted_diag_read {ι : Type*} [Fintype ι] (b c v : ι→K) :
    row b (diag c v)=row (fun i=>b i*c i) v := by
  simp only [row_apply,dotProduct,diag_apply,mul_assoc]

private theorem reflected_row_diag_advance {ι : Type*} [Fintype ι]
    (M : Matrix ι ι K) (w : ι→K) (k : ℕ) (v : ι→K) :
    row (reflectedStageRow M w k) v=
      ((k+1:ℕ):K)*row w (diag (fun i=>(reflectedClock M i)^k) (mat M v))-
      row w (diag (fun i=>(reflectedClock M i)^(k+1)) v) := by
  simp only [reflectedStageRow_pair,reflectedProbe,weighted_diag_read,pow_zero,mul_one]

private theorem diag_const_one {ι : Type*} (v : ι→K) :
    diag (fun _ : ι => (1:K)) v=v := by
  funext i
  simp only [diag_apply,one_mul]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The measured actual affine graph transports the first residual
to the exact unary-defect row, and every reflected row through the
second paid advance annihilates the transported original grade-eight
room. Only genuine ordinary order-twelve payment is used. -/
theorem actual_width_eighteen_affine_adjoint_reads
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {a d : Fin 16} (ad : a≠d) (θ : K) (choice : Sum (Fin 16) K)
    (sameClock : nodes A (pairIn a)=nodes A (pairIn d))
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v)
    {μ : K} (μnz : μ≠0) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    let B := prefixMatrix A (pairPrefixBound 16)
    let w := linearTailFold P T b
    let η := linearTailPenultAdvance A P
    let B' := affineConjugate B a d μ
    let w' := affineConjugateWeights a d μ w
    let η' := affineConjugateWeights a d μ η
    firstSeed B' w'=(-linearTailDiscrepancyCoefficient A b) • η' ∧
      ∀ k≤2, ∀ v∈treeSpace A 8,
        row (reflectedStageRow B' w' k)
          (affineCoordinateMix a d μ (prefixRestrict (pairPrefixBound 16) v))=0 := by
  let hk := pairPrefixBound 16
  let F : (Fin 18→K) →ₗ[K] (Fin 16→K) := prefixRestrict hk
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let S := linearTailCopy P T
  let B := prefixMatrix A hk
  let w := linearTailFold P T b
  let η := linearTailPenultAdvance A P
  let κ := linearTailDiscrepancyCoefficient A b
  let M := affineCoordinateMix a d μ
  let B' := affineConjugate B a d μ
  let w' := affineConjugateWeights a d μ w
  let η' := affineConjugateWeights a d μ η
  have folded := actual_width_eighteen_linear_tail_paid floor strict ho f6 no P T graph
  have cPrefix : nodes B=F (nodes A) := by
    have e := Φ_prefix strict hk (.leaf ◂ .leaf)
    simpa only [Φ,one_mul] using e
  have cAt (i : Fin 16) : nodes B i=nodes A (pairIn i) := congrFun cPrefix i
  have cEq : nodes B a=nodes B d := by rw [cAt,cAt,sameClock]
  have cNew : nodes B'=nodes B := affineConjugate_clock ad μnz cEq
  have cCopy : S (F (nodes A))=nodes A := by
    have v : nodes A∈treeSpace A 9 := by
      have e := Φ_mem_treeSpace A (.leaf ◂ .leaf) (by decide : ((.leaf ◂ .leaf : FiniteRootedTree).order : ℕ)≤9+1)
      simpa only [Φ,one_mul] using e
    exact graph _ v
  have power (k : ℕ) (u : Fin 16→K) :
      row w' (diag (fun i=>(reflectedClock B' i)^k) (M u))=
      row b (diag (fun i=>(reflectedClock A i)^k) (S u)) := by
    let f : K→K := fun z=>(1-z)^k
    have c1 : (fun i=>(reflectedClock B' i)^k)=fun i=>f (nodes B i) := by
      funext i
      rw [show reflectedClock B' i=(1:K)-nodes B' i from rfl,cNew]
    have c2 : (fun i=>f (nodes B i))=fun i=>f (nodes A (pairIn i)) :=
      funext (fun i=>congrArg f (cAt i))
    have t := affine_mix_diag_transport a d μ (nodes B) cEq f u
    have s := affine_tail_copy_diag_transport a d θ choice (nodes A) sameClock cCopy f u
    calc
      _ = row w' (M (diag (fun i=>f (nodes B i)) u)) := by rw [c1]; exact congrArg (row w') t.symm
      _ = row w (diag (fun i=>f (nodes B i)) u) := affineConjugateWeights_dual ad μnz _ _
      _ = row b (S (diag (fun i=>f (nodes B i)) u)) := linearTailFold_read P T _ b
      _ = _ := by rw [c2]; exact congrArg (row b) s
  have step (u : Fin 16→K) : mat B' (M u)=M (mat B u) :=
    affineConjugate_intertwines ad μnz u
  have paid0 (u : Fin 16→K) : row (firstSeed A b) (S u)=0 := by
    rw [←linearTailFold_read,folded.firstFold]
    simp
  have originalBalance (u : Fin 16→K) :
      row b (mat A (S u))=row b (diag (reflectedClock A) (S u)) := by
    have e := paid0 u
    change row (reflectedStageRow A b 0) (S u)=0 at e
    rw [reflected_row_diag_advance] at e
    apply sub_eq_zero.mp
    simpa only [Nat.zero_add,Nat.cast_one,one_mul,pow_zero,pow_one,diag_const_one] using e
  have paid0New (u : Fin 16→K) : row (firstSeed B' w') (M u) = (-κ)*row η' (M u) := by
    have deficit := linearTail_advanced_error_one_direction strict P T b (firstSeed A b)
      (actual_width_eighteen_nonalignable_terminal_contacts strict ho no).2.1
      folded.firstFold folded.advanceFold u
    change row b (mat A (S u))-row w (mat B u)=κ*row η u at deficit
    change row (reflectedStageRow B' w' 0) (M u)=(-κ)*row η' (M u)
    rw [reflected_row_diag_advance]
    have ordread : row w' (M (mat B u))=row w (mat B u) :=
      affineConjugateWeights_dual ad μnz _ _
    have etaread : row η' (M u)=row η u := affineConjugateWeights_dual ad μnz _ _
    have yread : row w' (diag (reflectedClock B') (M u))=row b (mat A (S u)) := by
      simpa only [pow_one,←originalBalance u] using power 1 u
    simp only [Nat.zero_add,Nat.cast_one,one_mul,pow_zero,pow_one,diag_const_one,step,ordread,yread,etaread]
    linear_combination -deficit
  change firstSeed B' w'=(-κ) • η' ∧ _
  refine ⟨?_,?_⟩
  · funext i
    let u := affineCoordinateMix a d μ⁻¹ (coordinate (K:=K) i)
    have inv : M u=coordinate i := by
      simpa only [inv_inv] using
        (affineCoordinateMix_inverse_left a d ad μ⁻¹ (inv_ne_zero μnz) (coordinate (K:=K) i))
    have e := paid0New u
    rw [inv,row_coordinate,row_coordinate] at e
    exact e
  · intro k k2 v hv
    have v9 := treeSpace_mono A (by decide : 8≤9) hv
    have cp : S (F v)=v := graph _ v9
    have av : mat A v∈treeSpace A 9 := mat_treeSpace A 8 hv
    have graphA : S (mat B (F v))=mat A v := by
      have p := graph _ av
      have op : F (mat A v)=mat B (F v) := by rw [←cp]; exact linearTail_mat_prefix strict P T (F v)
      rw [op] at p
      exact p
    have charged := mem_annih.mp (reflectedStageRow_annih ho 8 k (by omega)) _ hv
    rw [reflected_row_diag_advance] at charged ⊢
    rw [step,power,power,cp,graphA]
    exact charged

#print axioms actual_width_eighteen_affine_adjoint_reads

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
