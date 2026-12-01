module
public import ERK12WidthEighteenSpreadPaidPrimitive
public import ERK12WidthEighteenQZeroR3TwoMarksBeforeFourth
public import ERK12WidthEighteenQZeroR3TwoMarksTiming
public import ERK12NativeCenteredCardinalFourthBinding
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Two distinct measured head-only marks before the literal
fourth model opening in this original r=3 Q=0 chart force
the two real free cardinal primitives to make the certified
centered coefficient determinant zero. No fifth primitive
or reverse tableau is needed. -/
theorem actual_spread_qzero_rank_three_two_marks_before_fourth_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18}
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    {g : Fin 18 → K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (five : M.card=5)
    (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    (T : SharpRankThreeLiteralFifth A b w cut M)
    (two : (sharpFifthOpeningMarkSet T).card=2)
    (E : SharpRankThreeTwoMarksTiming T)
    (early : E.markOut ≤ E.fourthIn) : False := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let i := E.fourthIn
  let o := E.fourthOut
  let τ := c i
  let γ := c T.frame.lastOpening
  let S := M.erase γ
  let B := sharpFifthOpeningMarkSet T
  let Z := sharpFifthOpeningWeight T
  let J (t : K) := primitive (cardinalInput t)
  have ib : i ≤ o := by change i.val ≤ o.val; rw [E.fourthStep]; exact Nat.le_succ _
  have last : T.frame.lastOpening ≤ T.frame.base := by
    change T.frame.lastOpening.val ≤ T.frame.base.val
    rw [T.frame.step]
    exact Nat.le_succ _
  have ob := E.fourthEarly.trans last
  have oc := ob.trans T.frame.measured
  have ic := ib.trans oc
  have sfour : S.card=4 := by dsimp only [S]; rw [Finset.card_erase_of_mem T.clockMem,five]
  have τM : τ ∈ M := Finset.mem_of_mem_erase E.fourthModel
  have τγ : τ ≠ γ := Finset.ne_of_mem_erase E.fourthModel
  have freeτ : blockMatch c 1 U τ i.val := by
    by_contra no
    have m : τ ∈ sharpModelOpened A b M i := mem_sharpModelOpened.mpr ⟨τM,no⟩
    rw [E.oldModels] at m
    exact Finset.notMem_erase _ _ m
  have freeγ : blockMatch c 1 U γ i.val :=
    blockMatch_of_earlier_prefix (ib.trans E.fourthEarly) T.freeBefore
  have markAt (x : K) (xB : x ∈ B) :
      x ∉ M ∧ ¬blockMatch c w U x o.val := by
    have seen : x ∈ sharpNonmodelMarked A b w M E.markOut := by
      rw [E.completeAtMark]
      exact xB
    have p := mem_sharpNonmodelMarked.mp seen
    exact ⟨p.1,fun wfree=>p.2 (blockMatch_of_earlier_prefix (early.trans ib) wfree)⟩
  have every (t : K) (tr : originalLobattoClockD t=0)
      (free : blockMatch c 1 U t i.val) :
      ∃ Q : K[X],Q.natDegree ≤ 1 ∧ ∀ x ∈ S,(J t).eval x=Z x*Q.eval x := by
    obtain ⟨v,vU,P,Pd,trace⟩ := actual_qzero_spread_free_cardinal_next_step strict ho f6
      ic oc E.fourthStep.le late line head core Qzero tr free
    have dp : P.natDegree ≤ 3 := by
      by_cases pz : P=0
      · simp [pz]
      exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt pz).mpr Pd)
    have carry (x : K) : blockMatch c ((J t).eval x • (1:Fin 18→K)+(-P.eval x) • w) U x o.val :=
      all_raw_paid_global_trace_late_block_read vU trace x
    have J0 : (J t).eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
    have kill (x : K) (xB : x ∈ B) : P.eval x=0 := by
      have no := markAt x xB
      have scalar : blockMatch c ((J t).eval x • (1:Fin 18→K)) U x o.val := by
        by_cases z : x=0
        · rw [z,J0,zero_smul]
          exact blockMatch_zero_read
        exact blockMatch_smul_read _ (actual_qzero_nonmodel_constant_matches
          core (late.mono oc) Qzero z (fun hx=>no.1 ((model x).mpr hx)))
      by_contra off
      have e := blockMatch_sub_read scalar (carry x)
      have rep :
          ((J t).eval x • (1:Fin 18→K))-((J t).eval x • (1:Fin 18→K)+(-P.eval x) • w)=
            P.eval x • w := by
        funext j
        simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
        ring
      rw [rep] at e
      exact no.2 ((blockMatch_nonzero_smul_read off).mp e)
    obtain ⟨Q,Qd,fac⟩ := finite_clock_factors_divide_paid_polynomial B P (s:=1)
      (by rw [show B.card=2 from two]; exact dp) kill
    refine ⟨Q,Qd,fun x xs=>?_⟩
    have xm := Finset.mem_of_mem_erase xs
    have tie := blockMatch_of_earlier_prefix ob (T.frame.tied x xm).1
    have visible : ¬blockMatch c w U x o.val := by
      intro hidden
      have op : x ∈ sharpModelOpened A b M o := by rw [E.newModels]; exact xs
      have e := blockMatch_add_read tie (blockMatch_smul_read (T.frame.slope x) hidden)
      rw [sub_add_cancel] at e
      exact (mem_sharpModelOpened.mp op).2 e
    have rel := (blockMatch_two_feature_read_with_tie tie visible _ _).mp (carry x)
    have paid : (J t).eval x*T.frame.slope x=P.eval x :=
      sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using rel)
    have e := (eq_div_iff (T.frame.nonzero x xm)).mpr paid
    change (J t).eval x=(finiteClockFactors B).eval x/T.frame.slope x*Q.eval x
    rw [e,fac,eval_mul]
    ring
  have τr := (model τ).mp τM
  have γr := (model γ).mp T.clockMem
  obtain ⟨P,Pd,readP⟩ := every τ τr freeτ
  obtain ⟨Q,Qd,readQ⟩ := every γ γr freeγ
  exact two_literal_cardinal_primitives_not_affine_off_last S sfour
    (fun x hx=>(model x).mp (Finset.mem_of_mem_erase hx)) τγ τr γr
    (fun _ hx=>Finset.ne_of_mem_erase hx) Z P Q Pd Qd readP readQ

#print axioms actual_spread_qzero_rank_three_two_marks_before_fourth_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
