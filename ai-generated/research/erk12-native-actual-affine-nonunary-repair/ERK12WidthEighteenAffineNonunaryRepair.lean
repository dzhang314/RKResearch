module

public import ERKAffineTailProduct
public import ERKLinearTailAdvance
public import ERK12WidthEighteenLinearTailPaid
public import ERKUnaryDefectRepair

@[expose] public section

/-! # An actual affine two-row graph pays every nonunary size-eleven condition -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- With both scalar moment guards, the true affine graph at the
literal last two original rows gives a strictly explicit width-sixteen
tableau of ordinary order ten with only an exact unary error at
size eleven. The entire signed pairing on all retained columns
is preserved. The unary error is not fixed by this theorem. -/
theorem actual_width_eighteen_affine_nonunary_repair
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {a d : Fin 16} (ad : a<d) (θ : K) (choice : Sum (Fin 16) K)
    (anchors : ∀ s : FiniteRootedTree, (s.order : ℕ)≤5 →
      Φ s A (pairIn a)=Φ s A (pairIn d))
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v)
    (mass1 : linearTailFold (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice) b d≠0)
    (mass2 : linearTailFold (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice) b d+
      affineTailQuadraticCoefficient θ choice b≠0) :
    ∃ μ : K, μ≠0 ∧
      let P := affineReadbackRow a d θ
      let T := affineTailTerminalReadback a d choice
      let B := prefixMatrix A (pairPrefixBound 16)
      let w := linearTailFold P T b
      let η := linearTailPenultAdvance A P
      let B' := affineConjugate B a d μ
      let w' := affineConjugateWeights a d μ w
      let η' := affineConjugateWeights a d μ η
      (∀ i j, i≤j → B' i j=0) ∧ nodes B'=nodes B ∧ HasOrder 10 B' w' ∧
      HasOnlyUnaryDefect 11 B' w' η' (linearTailDiscrepancyCoefficient A b) ∧
      ∀ u v : Fin 16→K,
        row b ((linearTailCopy P T u)*(linearTailCopy P T v))=
          row w' ((affineCoordinateMix a d μ u)*(affineCoordinateMix a d μ v)) := by
  let hk := pairPrefixBound 16
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let B := prefixMatrix A hk
  let w := linearTailFold P T b
  let η := linearTailPenultAdvance A P
  let κ := linearTailDiscrepancyCoefficient A b
  let δ := affineTailQuadraticCoefficient θ choice b
  let μ := (w d+δ)/(w d)
  let B' := affineConjugate B a d μ
  let w' := affineConjugateWeights a d μ w
  let η' := affineConjugateWeights a d μ η
  have μnz : μ≠0 := div_ne_zero mass2 mass1
  have times : μ*w d=w d+δ := div_mul_cancel₀ _ mass1
  have pay : (μ-1)*w d=δ := by linear_combination times
  have folded := actual_width_eighteen_linear_tail_paid floor strict ho f6 no P T graph
  have pair (u v : Fin 16→K) :
      row b ((linearTailCopy P T u)*(linearTailCopy P T v))=
        row w' ((affineCoordinateMix a d μ u)*(affineCoordinateMix a d μ v)) :=
    affine_tail_conjugate_product_pairing ad.ne μnz θ choice b pay u v
  have matStrict : ∀ i j, i≤j → B' i j=0 :=
    affineConjugate_strict ad.le μ (prefix_strict_lower strict hk)
  have retained (s : FiniteRootedTree) : Φ s B=prefixRestrict hk (Φ s A) := Φ_prefix strict hk s
  have matched (s : FiniteRootedTree) (h : (s.order : ℕ)≤5) : Φ s B a=Φ s B d := by
    simpa only [retained,prefixRestrict_apply] using anchors s h
  have clock : nodes B a=nodes B d := by
    have q := matched (.leaf ◂ .leaf) (by decide)
    simpa only [Φ,one_mul] using q
  have clockInv : nodes B'=nodes B := affineConjugate_clock ad.ne μnz clock
  have step := affineConjugate_intertwines (A:=B) ad.ne μnz
  have transport (s : FiniteRootedTree) (h : (s.order : ℕ)≤10) :
      Φ s B'=affineCoordinateMix a d μ (Φ s B) :=
    affineConjugate_tree_transport ad.ne μnz 5 matched s (by exact h)
  have copy (s : FiniteRootedTree) (h : (s.order : ℕ)≤10) :
      Φ s A=linearTailCopy P T (Φ s B) := by
    rw [retained]
    exact (graph _ (Φ_mem_treeSpace A s h)).symm
  have order10 : HasOrder 10 B' w' := by
    intro s h
    change (s.factorial : K)*row w' (Φ s B')=1
    rw [transport s h,affineConjugateWeights_dual ad.ne μnz]
    exact folded.orderTen s h
  refine ⟨μ,μnz,matStrict,clockInv,order10,?_,pair⟩
  intro s size
  have exactA := ho s (by omega)
  change (s.factorial : K)*row b (Φ s A)=1 at exactA
  change (s.factorial : K)*(row w' (Φ s B')+κ*unaryDefectRead B' η' s)=1
  have equality : row b (Φ s A)=row w' (Φ s B')+κ*unaryDefectRead B' η' s := by
    cases s with
    | leaf =>
      change (1:ℕ)=11 at size
      omega
    | butcherProduct left right =>
      have sizes : (left.order : ℕ)+(right.order : ℕ)=11 := by
        simpa only [FiniteRootedTree.order,PNat.add_coe] using size
      have leftPos := left.order.pos
      have rightPos := right.order.pos
      have l10 : (left.order : ℕ)≤10 := by omega
      have r10 : (right.order : ℕ)≤10 := by omega
      have liftRight := copy right r10
      have advance : mat A (Φ right A) = mat A (linearTailCopy P T (Φ right B)) := by
        rw [←liftRight]
      have transRight : mat B' (Φ right B')=affineCoordinateMix a d μ (mat B (Φ right B)) := by
        rw [transport right r10]
        exact step _
      cases left with
      | leaf =>
        have h := linearTail_advanced_error_one_direction strict P T b (firstSeed A b)
          (actual_width_eighteen_nonalignable_terminal_contacts strict ho no).2.1
          folded.firstFold folded.advanceFold (Φ right B)
        change row b (mat A (linearTailCopy P T (Φ right B)))-row w (mat B (Φ right B))=
          κ*row η (Φ right B) at h
        simp only [Φ,one_mul,unaryDefectRead]
        change row b (mat A (Φ right A))=
          row w' (mat B' (Φ right B'))+κ*row η' (Φ right B')
        have weightRead : row w' (affineCoordinateMix a d μ (mat B (Φ right B)))=
            row w (mat B (Φ right B)) := affineConjugateWeights_dual ad.ne μnz _ _
        have defectRead : row η' (Φ right B')=row η (Φ right B) := by
          rw [transport right r10]
          exact affineConjugateWeights_dual ad.ne μnz _ _
        rw [advance,transRight,weightRead,defectRead]
        linear_combination h
      | butcherProduct l₁ l₂ =>
        have lb : 2≤( (l₁ ◂ l₂).order : ℕ) := by
          have e₁ := l₁.order.pos
          have e₂ := l₂.order.pos
          simp only [FiniteRootedTree.order,PNat.add_coe]
          omega
        have r9 : (right.order : ℕ)≤9 := by omega
        have trueAdv : mat A (Φ right A)∈treeSpace A 9 :=
          mat_treeSpace A 8 (Φ_mem_treeSpace A right r9)
        have liftAdv : mat A (Φ right A)=linearTailCopy P T (mat B (Φ right B)) := by
          have q := graph _ trueAdv
          rw [advance,linearTail_mat_prefix strict P T] at q
          rw [advance]
          exact q.symm
        change row b (Φ (l₁ ◂ l₂) A * mat A (Φ right A))=
          row w' (Φ (l₁ ◂ l₂) B' * mat B' (Φ right B'))+κ*0
        rw [copy _ l10,liftAdv,transport _ l10,transRight,mul_zero,add_zero]
        exact pair _ _
  rw [←equality]
  exact exactA

#print axioms actual_width_eighteen_affine_nonunary_repair

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
