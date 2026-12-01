module
public import ERK12WidthEighteenQZeroRankTwoOneBeforeFourth
public import ERK12WidthEighteenSpreadQZeroBeforeFifthFactoredPayment
public import ERK12WidthEighteenQZeroFourthOpening
public import ERK12NativeCommonConsecutivePaidOpeningsExit
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- When the sole early mark is already present at the fourth
opening, its factor is unchanged at both final openings.
The two actual advances pay consecutive one-free scalar flags. -/
theorem actual_spread_qzero_rank_two_one_mark_before_fourth_false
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
    (same : sharpNonmodelMarked A b w M F.o=sharpNonmodelMarked A b w M T.last)
    (one : (sharpNonmodelMarked A b w M T.last).card=1) : False := by
  let γ := nodes A T.last
  let δ := nodes A F.i
  let B := sharpNonmodelMarked A b w M T.last
  let Z (x : K) := (finiteClockFactors B).eval x/T.slope x
  let H := sharpNonmodelMarked A b w M
  change H F.o=B at same
  change B.card=1 at one
  have go : H F.i=B := F.sameMarks.symm.trans same
  have fifthSame : H T.base=B :=
    sharp_model_row_leaves_nonmodel_head_events (b:=b) (w:=w) T.step T.lastMem
  have Z0 (x : K) (xm : x ∈ M) : Z x ≠ 0 :=
    div_ne_zero (finite_clock_factors_eval_nonzero B (fun xb=>(mem_sharpNonmodelMarked.mp xb).1 xm))
      (T.nz x xm)
  have x0 (x : K) (xm : x ∈ M) : x ≠ 0 := by
    intro h
    have r := (model x).mp xm
    rw [h] at r
    norm_num [originalLobattoClockD] at r
  have last : T.last ≤ T.base := by change T.last.val ≤ T.base.val; rw [T.step]; exact Nat.le_succ _
  have prev : F.i ≤ F.o := by change F.i.val ≤ F.o.val; rw [F.step]; exact Nat.le_succ _
  have out4 := F.prior.trans last
  have in4 := prev.trans out4
  have pay4 := actual_spread_qzero_paid_factored_rooms strict ho f6 T in4 out4 F.step.le late line pure head
    core Qzero model (s:=0) (t:=1)
    (by change (H F.i).card+0 < 2; rw [go,one]; decide)
    (by change 2 ≤ (H F.o).card+1; rw [same,one])
  have pay5 := actual_spread_qzero_paid_factored_rooms strict ho f6 T last le_rfl T.step.le late line pure head
    core Qzero model (s:=0) (t:=1)
    (by change B.card+0 < 2; rw [one]; decide)
    (by change 2 ≤ (H T.base).card+1; rw [fifthSame,one])
  apply fixed_two_consecutive_paid_openings_false M five (fun x xm=>(model x).mp xm)
    x0 T.lastMem F.clockMem F.apart Z Z0
  · intro f P fd f0 pd rr
    obtain ⟨Q,Qd,r⟩ := pay4 f P fd f0 pd (fun x hx=>by
      rw [F.before] at hx
      have p := rr x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      change f.eval x=(finiteClockFactors (H F.i)).eval x/T.slope x*P.eval x
      rwa [go])
    refine ⟨Q,Qd,fun x xm xγ=>?_⟩
    have p := r x (show x ∈ sharpModelOpened A b M F.o by rw [F.after]; exact Finset.mem_erase.mpr ⟨xγ,xm⟩)
    change (primitive f).eval x=(finiteClockFactors (H F.o)).eval x/T.slope x*Q.eval x at p
    rwa [same] at p
  · intro f P fd f0 pd rr
    obtain ⟨Q,Qd,r⟩ := pay5 f P fd f0 pd (fun x hx=>by
      rw [sharp_five_openings_last_model_set T] at hx
      exact rr x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
    refine ⟨Q,Qd,fun x xm=>?_⟩
    have p := r x (show x ∈ sharpModelOpened A b M T.base by rwa [T.full])
    change (primitive f).eval x=(finiteClockFactors (H T.base)).eval x/T.slope x*Q.eval x at p
    rwa [fifthSame] at p

#print axioms actual_spread_qzero_rank_two_one_mark_before_fourth_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
