module
public import ERK12WidthEighteenQZeroRankTwoTwoBeforeFourth
public import ERK12WidthEighteenSpreadQZeroBeforeFifthPayment
public import ERK12WidthEighteenQZeroFourthOpening
public import ERK12NativeTwoFreePayoutOneParameter
public import ERKNativeFiniteClockFactors
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Two foreign marks already at the fourth opening leave only
a scalar output-head factor below the grade-six cap. The two
free literal cardinals at its input cannot both pay that same
one-line parameter on the four output model sites. -/
theorem actual_spread_qzero_rank_two_two_marks_before_fourth_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18} {M : Finset K} {w : Fin 18→K}
    {T : SharpQZeroFiveOpenings A b w cut M 2} (F : SharpQZeroFourthOpening T)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 2)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (2+1))
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (five : M.card=5) (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0)
    (two : (sharpNonmodelMarked A b w M F.o).card=2) : False := by
  let γ := nodes A T.last
  let δ := nodes A F.i
  let S := M.erase γ
  let B := sharpNonmodelMarked A b w M F.o
  let Z (x : K) := (finiteClockFactors B).eval x/T.slope x
  have quo : T.last ≤ T.base := by change T.last.val ≤ T.base.val; rw [T.step]; exact Nat.le_succ _
  have iO : F.i ≤ F.o := by change F.i.val ≤ F.o.val; rw [F.step]; exact Nat.le_succ _
  have new := F.prior.trans quo
  have old := iO.trans new
  have read (a : K) (aM : a ∈ M) (clear : a ∉ sharpModelOpened A b M F.i) :
      ∃ k : K,∀ x ∈ S,(primitive (cardinalInput a)).eval x=Z x*k := by
    let f := cardinalInput a
    have r := (model _).mp aM
    have exactRead (x : K) (xo : x ∈ sharpModelOpened A b M F.i) :
        f.eval x*T.slope x=(0:K[X]).eval x := by
      have xM := (mem_sharpModelOpened.mp xo).1
      have off : x ≠ a := by
        intro e
        subst x
        exact clear xo
      rw [show f.eval x=0 from cardinal_input_other_zero a x off r ((model _).mp xM),
        zero_mul,eval_zero]
    obtain ⟨P,Pd,modelRead,markRead⟩ := actual_spread_qzero_paid_before_fifth strict ho f6 T
      old new F.step.le late line pure head core Qzero model f 0 (cardinal_input_degree _)
      (cardinal_input_anchored _) (by simp) exactRead (fun _ _=>eval_zero)
    obtain ⟨Q,Qd,fac⟩ := finite_clock_factors_divide_paid_polynomial B P (s:=0)
      (by change B.card=2 at two; rw [two,Nat.add_zero]; exact Pd) markRead
    have h : Q=C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_antisymm Qd (Nat.zero_le _))
    have v (x : K) : Q.eval x=Q.coeff 0 := by conv_lhs => rw [h,eval_C]
    refine ⟨Q.coeff 0,fun x xm=>?_⟩
    have paid := modelRead x (show x ∈ sharpModelOpened A b M F.o by rw [F.after]; exact xm)
    rw [fac,eval_mul,v x] at paid
    have q := (eq_div_iff (T.nz x (Finset.mem_of_mem_erase xm))).mpr paid
    dsimp only [Z]
    rw [q]
    ring
  have freeγ : γ ∉ sharpModelOpened A b M F.i := by
    rw [F.before]
    intro h
    exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h) : γ ≠γ) rfl
  have freeδ : δ ∉ sharpModelOpened A b M F.i := by
    rw [F.before]
    exact Finset.notMem_erase _ _
  obtain ⟨p,pr⟩ := read γ T.lastMem freeγ
  obtain ⟨q,qr⟩ := read δ F.clockMem freeδ
  have four : S.card=4 := by dsimp only [S]; rw [Finset.card_erase_of_mem T.lastMem,five]
  exact two_distinct_free_cardinal_payouts_not_one_parameter S four
    (fun x xm=>(model x).mp (Finset.mem_of_mem_erase xm)) ((model _).mp T.lastMem)
    ((model _).mp F.clockMem) F.apart.symm Z p q pr qr

#print axioms actual_spread_qzero_rank_two_two_marks_before_fourth_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
