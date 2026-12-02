module

public import ERKAffinePrefixTreeImage
public import ERK12WidthEighteenAffineAdjointReads
public import ERK12WidthEighteenAffineNonunaryRepair
public import ERKUnaryDefectParallelFloor
public import ERKLastTwoPairTripleAdjoint

@[expose] public section

/-! # A repaired affine prefix forces two paid parallel retained stages -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

/-- All indices here are the literal final two of the retained width-sixteen tableau. -/
structure AffineParallelData (B : Matrix (Fin 16) (Fin 16) K)
    (w η : Fin 16→K) : Prop where
  kernel : ∀ v, row η v=0 ↔ v∈treeSpace B 8
  lastLive : w (Fin.last 15)≠0
  penultLive : w (pairPenult 14)≠0
  same : nodes B (pairPenult 14)=nodes B (Fin.last 15)
  lastOff : reflectedClock B (Fin.last 15)≠0
  noTap : B (Fin.last 15) (pairPenult 14)=0
  balance : w (Fin.last 15) • coordinate (K:=K) (pairPenult 14)-
    w (pairPenult 14) • coordinate (Fin.last 15)∈treeSpace B 8

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- If the affine repair pays all nonunary conditions at size eleven,
then the genuine grade-eight image has exactly one missing dimension.
Its three reflected adjoints become collinear, so the ordinary order
floor forces both final retained stages to be live, parallel, and
to have their literal mass-balanced column in that grade-eight image. -/
theorem actual_width_eighteen_affine_parallel_data
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {a d : Fin 16} (ad : a≠d) (θ : K) (choice : Fin 16⊕K)
    (anchors : ∀ t : FiniteRootedTree, (t.order : ℕ)≤5 →
      Φ t A (pairIn a)=Φ t A (pairIn d))
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v)
    {μ : K} (μnz : μ≠0) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    let B := affineConjugate (prefixMatrix A (pairPrefixBound 16)) a d μ
    let w := affineConjugateWeights a d μ (linearTailFold P T b)
    let η := affineConjugateWeights a d μ (linearTailPenultAdvance A P)
    (∀ i j, i≤j → B i j=0) → HasOrder 10 B w →
    HasOnlyUnaryDefect 11 B w η (linearTailDiscrepancyCoefficient A b) →
    AffineParallelData B w η := by
  classical
  let hk := pairPrefixBound 16
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let S := linearTailCopy P T
  let B := affineConjugate (prefixMatrix A hk) a d μ
  let w := affineConjugateWeights a d μ (linearTailFold P T b)
  let η := affineConjugateWeights a d μ (linearTailPenultAdvance A P)
  let κ := linearTailDiscrepancyCoefficient A b
  let V := treeSpace B 8
  let L : (Fin 18→K) →ₗ[K] (Fin 16→K) := (affineCoordinateMix a d μ).comp (prefixRestrict hk)
  let i := pairPenult 14
  let j := Fin.last 15
  let y := reflectedClock B j
  change (∀ i j, i≤j → B i j=0) → HasOrder 10 B w → HasOnlyUnaryDefect 11 B w η κ → AffineParallelData B w η
  intro strictB O gap
  have measured := actual_minimum_nonaligned_clock_tight strict ho f6
    (fun h=>no ⟨A,b,strict,ho,h⟩)
  have folded := actual_width_eighteen_linear_tail_paid floor strict ho f6 no P T graph
  have kn : κ≠0 := folded.nonzero
  have image : V=(treeSpace A 8).map L :=
    affine_prefix_treeSpace_image strict hk ad μnz 5 8 anchors (by decide)
  have dimV : finrank K V=15 := by
    rw [image,finrank_image_of_exact_readback _ _ (fun v=>S (affineCoordinateMix a d μ⁻¹ v))]
    · exact measured.rankEight
    · intro v hv
      change S (affineCoordinateMix a d μ⁻¹ (affineCoordinateMix a d μ (prefixRestrict hk v)))=v
      rw [affineCoordinateMix_inverse_left a d ad μ μnz]
      exact graph _ (treeSpace_mono A (by decide : 8≤9) hv)
  have symb := actual_width_eighteen_affine_adjoint_reads floor strict ho f6 no ad θ choice
    (by simpa only [Φ,one_mul] using anchors (.leaf ◂ .leaf) (by decide)) graph μnz
  have first : reflectedStageRow B w 0=(-κ) • η := symb.1
  have allPay (k : ℕ) (k2 : k≤2) : reflectedStageRow B w k∈annih V := by
    apply mem_annih.mpr
    intro v hv
    rw [image] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact symb.2 k k2 u hu
  have en : η≠0 := by
    intro ez
    apply floor B w strictB
    intro t t11
    by_cases t10 : (t.order : ℕ)≤10
    · exact O t t10
    · have h := gap t (by omega)
      have err : unaryDefectRead B η t=0 := by
        rw [ez]
        cases t with
        | leaf => rfl
        | butcherProduct t u =>
          cases t with
          | leaf => simp only [unaryDefectRead,row_apply,zero_dotProduct]
          | butcherProduct a d => rfl
      rw [err,mul_zero,add_zero] at h
      exact h
  have pay : η∈annih V := by
    have err := allPay 0 (by decide)
    rw [first] at err
    exact (Submodule.smul_mem_iff _ (neg_ne_zero.mpr kn)).mp err
  have dimAnn : finrank K (annih V)=1 := by
    have h := finrank_annih V
    rw [dimV,Fintype.card_fin] at h
    omega
  have classified : annih V=K∙η := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr pay)
    rw [dimAnn,finrank_span_singleton en]
  have kernel (v : Fin 16→K) : row η v=0 ↔ v∈V := by
    constructor
    · intro h
      rw [←annih_annih V]
      apply mem_annih.mpr
      intro r hr
      rw [classified] at hr
      obtain ⟨x,rfl⟩ := Submodule.mem_span_singleton.mp hr
      rw [row_apply,dotProduct_comm,smul_dotProduct,←row_apply,h,smul_zero]
    · exact fun h=>mem_annih.mp pay _ h
  obtain ⟨live,off,ηj,last⟩ :=
    strict_unary_gap_final_data (n:=15) floor strictB (by decide) O gap pay kn first
  have lines (k : ℕ) (k2 : k≤2) : reflectedStageRow B w k=(-(κ*y^k)) • η := by
    have line := exact_row_on_one_kernel (reflectedStageRow B w k) η j ηj
      (fun v hv=> mem_annih.mp (allPay k k2) _ ((kernel v).mp hv))
    have tail (l : Fin 16) (hl : j<l) : reflectedStageWeight B w k l=0 :=
      False.elim (not_lt_of_ge (Fin.le_last l) hl)
    have zero : (Bᵀ*ᵥreflectedStageWeight B w k) j=0 :=
      transpose_tail_zero strictB tail le_rfl
    have atEnd : reflectedStageRow B w k j=-(w j*y^(k+1)) := by
      simp only [reflectedStageRow,Pi.sub_apply,Pi.smul_apply,zero,smul_zero,zero_sub,
        reflectedStageWeight,y]
    have factor : -(w j*y^(k+1))/η j=-(κ*y^k) := by
      apply (div_eq_iff ηj).mpr
      rw [pow_succ]
      linear_combination y^k*last
    rw [line,atEnd,factor]
  obtain ⟨tap,liveP,sameY,penult⟩ :=
    strict_unary_gap_parallel_last_two (n:=14) floor strictB (by decide) O gap pay kn live off lines
  have same : nodes B i=nodes B j := by
    change 1-nodes B i=1-nodes B j at sameY
    linear_combination -sameY
  have balance : row η (w j • coordinate i-w i • coordinate j)=0 := by
    rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ kn
    rw [mul_zero]
    linear_combination w j*penult-w i*last
  exact ⟨kernel,live,liveP,same,off,tap,(kernel _).mp balance⟩

#print axioms actual_width_eighteen_affine_parallel_data

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
