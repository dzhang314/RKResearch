module

public import ERKLastTwoPairUnaryGap
public import ERKLastTwoPairKernel
public import ERKLastTwoPairTripleAdjoint
public import ERKUnaryDefectParallelFloor
public import ERK12WidthEighteenParallelPair

@[expose] public section

/-! # Exact literal two-copy chart exits at minimum width eighteen -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Once the actual last two original stages are the two later copies,
the whole copied chart is impossible. The earlier representatives may
coincide (a triple), and neither a first-seed eigen assumption nor a
nonzero penultimate first residual is required. The only external
callback is the checked characteristic-zero width-sixteen order-eleven
floor; the chronology locating the literal later pair is separate. -/
theorem actual_minimum_literal_two_copies_false
    (floor : ∀ (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16 → K),
      (∀ i j, i ≤ j → T i j=0) → HasOrder 11 T w → False)
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    (x z : Fin 16)
    (shape : annih (treeSpace A 9) =
      K ∙ terminalPairContrast (pairLast 16) x ⊔ K ∙ terminalPairContrast (pairPenult 16) z)
    (arrive : firstSeed A b (pairLast 16)≠0) : False := by
  let B := pairPrefix A
  let w := terminalPairFold x z b
  let η := terminalPairAdvance A x z (pairPenult 16) z
  let r := firstSeed A b
  let κ := b (pairPenult 16)-b (pairLast 16)*(r (pairPenult 16)/r (pairLast 16))
  let j : Fin 16 := Fin.last 15
  let i : Fin 16 := pairPenult 14
  let y := reflectedClock B j
  have strictB : ∀ i j, i ≤ j → B i j=0 := prefix_strict_lower strict (pairPrefixBound 16)
  have O := terminalPairFold_paid_order_and_reverse strict ho (by decide) x z shape arrive
  have ord : HasOrder 10 B w := O.1
  have first : reflectedStageRow B w 0 = (-κ) • η := by
    have h := O.2 0 (by decide)
    simpa only [Nat.zero_add,Nat.cast_one,one_mul,reflectedStageWeight,pow_zero,mul_one] using h
  have gap : HasOnlyUnaryDefect 11 B w η κ :=
    terminalPairFold_has_only_unary_defect strict ho (by decide) x z shape arrive
  have stop (defect : ∀ t, κ * unaryDefectRead B η t=0) : False := by
    apply floor B w strictB
    intro t ht
    by_cases le : (t.order : ℕ) ≤ 10
    · exact ord t le
    · have top : (t.order : ℕ)=11 := by omega
      simpa only [defect,add_zero,row_apply] using gap t top
  have kn : κ≠0 := by
    intro a
    exact stop (fun _=>by rw [a,zero_mul])
  have en : η≠0 := by
    intro e
    apply stop
    intro t
    rw [e]
    cases t with
    | leaf => simp only [unaryDefectRead,mul_zero]
    | butcherProduct a u =>
      cases a with
      | leaf => simp only [unaryDefectRead,row_apply,zero_dotProduct,mul_zero]
      | butcherProduct a d => simp only [unaryDefectRead,mul_zero]
  have nonaligned : firstSeed A b≠0 := fun e=>arrive (congrFun e _)
  have F := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have rk9 : finrank K (annih (treeSpace A 9))=2 := by
    have k := finrank_annih (treeSpace A 9)
    rw [Fintype.card_fin] at k
    change WidthTreeRank A 9+_ = 18 at k
    rw [F.rankNine] at k
    omega
  have rk8 : finrank K (annih (treeSpace A 8))=3 := by
    have k := finrank_annih (treeSpace A 8)
    rw [Fintype.card_fin] at k
    change WidthTreeRank A 8+_ = 18 at k
    rw [F.rankEight] at k
    omega
  have ker := terminalPairAdvance_exact_previous_kernel (g:=8) strict x z shape rk9 rk8 en
  have pay : η∈annih (treeSpace B 8) := ker.2
  obtain ⟨live,off,hn,read⟩ :=
    strict_unary_gap_final_data (n:=15) floor strictB (by decide) ord gap pay kn first
  have cn : nodes A∈treeSpace A 9 := by
    have q := Φ_mem_treeSpace A (.leaf ◂ .leaf) (j:=9) (by decide)
    simpa only [Φ,one_mul] using q
  obtain ⟨cx,cz⟩ := (terminalPairShape_iff shape _).mp cn
  have copied (v : Fin 18 → K) (hv : v∈treeSpace A 9) :
      terminalPairCopy x z (prefixRestrict (pairPrefixBound 16) v)=v := by
    obtain ⟨a,d⟩ := (terminalPairShape_iff shape _).mp hv
    exact terminalPairCopy_restrict x z v a d
  have lines (k : ℕ) (hk : k ≤ 2) : reflectedStageRow B w k=(-(κ*y^k)) • η := by
    have h := terminalPairFold_three_reflected_lines (n:=15) strict ho (by decide)
      x z cx cz copied η hn (fun v hv=>(ker.1 v).mp hv) k hk
    change reflectedStageRow B w k = (-(w j*y^(k+1))/η j) • η at h
    have factor : -(w j*y^(k+1))/η j=-(κ*y^k) := by
      apply (div_eq_iff hn).mpr
      rw [pow_succ]
      linear_combination y^k*read
    rw [h,factor]
  obtain ⟨_,pLive,same,pen⟩ :=
    strict_unary_gap_parallel_last_two (n:=14) floor strictB (by decide) ord gap pay kn live off lines
  have balance : row η (w j • coordinate i - w i • coordinate j)=0 := by
    rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ kn
    rw [mul_zero]
    linear_combination w j*pen-w i*read
  have node (k : Fin 16) : nodes B k=nodes A (pairIn k) :=
    congrFun (prefix_mulVec strict (pairPrefixBound 16) (1 : Fin 18 → K)) k
  have hclock : nodes A (pairIn i)=nodes A (pairIn j) := by
    change 1-nodes B i=1-nodes B j at same
    rw [node i,node j] at same
    linear_combination -same
  exact actual_minimum_paid_parallel_pair_false strict ho f6 nonaligned x z i j
    (by decide) cx cz shape hclock pLive live ((ker.1 _).mp balance)

#print axioms actual_minimum_literal_two_copies_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
