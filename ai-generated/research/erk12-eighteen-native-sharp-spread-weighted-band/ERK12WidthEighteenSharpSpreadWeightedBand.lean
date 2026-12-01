module
public import ERK12WidthEighteenSharpHClockCount
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock ERK11BudgetFive
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A weighted polynomial row cannot be localized on an arbitrary
mask of clock labels when enough different active labels are
omitted. This is literal support, regardless of signed sums. -/
theorem weighted_band_zero_of_finite_label_support {s k : ℕ} {y h v : Fin s→K}
    {labels : Finset K}
    (away : k ≤ (weightedSites y h \ labels).card)
    (read : v ∈ weightedBand y h k) (support : ∀ i,y i ∉ labels → v i=0) : v=0 := by
  obtain ⟨P,pd,rep⟩ := mem_weightedBand.mp read
  have vanish (x : K) (xm : x ∈ weightedSites y h \ labels) : P.eval x=0 := by
    obtain ⟨active,off⟩ := Finset.mem_sdiff.mp xm
    obtain ⟨i,hi,eq⟩ := mem_weightedSites.mp active
    have e := congrFun rep i
    rw [weightedEval_apply,eq,support i (by rw [eq]; exact off)] at e
    exact (mul_eq_zero.mp e).resolve_right hi
  have zero : P=0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero _ (pd.trans_le
    (WithBot.coe_le_coe.mpr away)) vanish
  rw [zero,map_zero] at rep
  exact rep.symm

variable [CharZero K]

/-- The original weighted clock spread of grade five is contained
in the full actual h-polynomial degree-four bank. Clock multiplication
uses the literal C=1−Y and does not introduce quotient-order claims. -/
theorem actual_sharp_weighted_spread_in_band
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    (sharpForwardClockSpread A).map (diag b) ≤ weightedBand (reflectedClock A) (quadraticSeed A b) 5 := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let R := weightedBand y h 5
  have quintic (v : Fin 18→K) (vF : v ∈ zeroSpace A 5) :
      ∃ P : K[X],P.degree < (4:WithBot ℕ) ∧ weightedEval y h P=diag b v := by
    have paid := paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem vF)
    rw [(actual_sharp_reverse_h_band strict ho f6).2.1] at paid
    exact mem_weightedBand.mp paid
  have comm (v : Fin 18→K) : diag b (diag (nodes A) v)=diag (nodes A) (diag b v) := by
    funext i
    simp only [diag_apply]
    ring
  have shift (P : K[X]) : weightedEval y h ((1-X)*P)=diag (nodes A) (weightedEval y h P) := by
    funext i
    simp only [weightedEval_apply,diag_apply,eval_mul,eval_sub,eval_one,eval_X]
    change (1-(1-nodes A i))*P.eval (y i)*h i=nodes A i*(P.eval (y i)*h i)
    ring
  rintro _ ⟨v,vS,rfl⟩
  obtain ⟨u,uF,_,⟨w,wF,rfl⟩,rfl⟩ := Submodule.mem_sup.mp vS
  obtain ⟨P,Pd,Pread⟩ := quintic u uF
  obtain ⟨Q,Qd,Qread⟩ := quintic w wF
  rw [map_add,comm,←Qread,←shift]
  apply R.add_mem (mem_weightedBand.mpr ⟨P,Pd.trans (by decide),Pread⟩)
  have Qn : Q.natDegree ≤ 3 := by
    by_cases z : Q=0
    · simp [z]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt z).mpr Qd)
  have linear : (1-(X:K[X])).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have degree : ((1-X)*Q).natDegree ≤ 4 := natDegree_mul_le_of_le linear Qn
  exact mem_weightedBand.mpr ⟨(1-X)*Q,degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show ((1-X)*Q).natDegree < 5 from Nat.lt_succ_of_le degree)),rfl⟩

/-- With the exact six active h labels, the degree-four spread
cannot have a nonzero true weighted column on one clock, and a
true E6 annihilator cannot have nonzero support on two clocks. -/
theorem actual_sharp_two_local_mask_exits
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    (∀ v ∈ sharpForwardClockSpread A,∀ a : K,
      (∀ i,reflectedClock A i ≠ a → diag b v i=0) → v ∈ ghostSpace b) ∧
    (∀ u ∈ annih (treeSpace A 6),∀ a d : K,
      (∀ i,reflectedClock A i ≠ a → reflectedClock A i ≠ d → u i=0) → u=0) := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let S := weightedSites y h
  have six : 6 ≤ S.card := actual_sharp_full_h_six_clocks strict ho f6
  have debit (M : Finset K) : S.card ≤ (S \ M).card+M.card := by
    have exactCount := Finset.card_sdiff_add_card_inter S M
    have rest := Finset.card_le_card (Finset.inter_subset_right : S∩M⊆M)
    omega
  constructor
  · intro v vS a loc
    change diag b v=0
    have use := actual_sharp_weighted_spread_in_band strict ho f6 (Submodule.mem_map_of_mem vS)
    have bound : 5 ≤ (S \ {a}).card := by
      have b := debit ({a}:Finset K)
      rw [Finset.card_singleton] at b
      omega
    exact weighted_band_zero_of_finite_label_support bound use (fun i off=>loc i (by
      change y i ≠ a
      simpa only [Finset.mem_singleton] using off))
  · intro u uW a d loc
    rw [(actual_sharp_reverse_h_band strict ho f6).2.1] at uW
    have bound : 4 ≤ (S \ {a,d}).card := by
      have b := debit ({a,d}:Finset K)
      have cc : ({a,d}:Finset K).card ≤ 2 := by
        exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
      omega
    refine weighted_band_zero_of_finite_label_support bound uW (fun i off=>loc i ?_ ?_)
    · intro bad
      exact off (Finset.mem_insert.mpr (Or.inl (show y i=a from bad)))
    · intro bad
      exact off (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (show y i=d from bad)))

#print axioms weighted_band_zero_of_finite_label_support
#print axioms actual_sharp_weighted_spread_in_band
#print axioms actual_sharp_two_local_mask_exits
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
