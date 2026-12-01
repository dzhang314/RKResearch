module
public import ERK12WidthEighteenQZeroRankTwoNoEarlyMark
public import ERK12WidthEighteenSpreadQZeroRankTwoFirstReads
public import ERK12WidthEighteenSpreadGradeSevenPaidShadow
public import ERK12NativeRankTwoCubicExit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The actual rank-two zero-numerator chart cannot have an
empty early mark set. The first two post-opening transitions
are paid at original grade six; their residual head then pays
the literal third transition at original grade seven. -/
theorem actual_spread_qzero_rank_two_empty_opening_base_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18}
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 2)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (2+1))
    {g : Fin 18 → K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (five : M.card=5) (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    (T : SharpQZeroFiveOpenings A b w cut M 2)
    (empty : sharpFixedOpeningEvents A b w M T.slope T.base=∅) : False := by
  obtain ⟨E⟩ := sharp_qzero_select_three_events_of_empty T empty
  obtain ⟨a1,a2,k,k0,weight⟩ :=
    actual_spread_qzero_rank_two_first_two_reads strict ho f6 late line pure head
      core Qzero five model T E
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let s := c E.s
  have iJ : E.i ≤ E.j := by change E.i.val ≤ E.j.val; rw [E.firstStep]; exact Nat.le_succ _
  have uV : E.u ≤ E.v := by change E.u.val ≤ E.v.val; rw [E.nextStep]; exact Nat.le_succ _
  have sT : E.s ≤ E.t := by change E.s.val ≤ E.t.val; rw [E.lastStep]; exact Nat.le_succ _
  have bs : T.base ≤ E.s := E.base.trans (iJ.trans (E.middle.trans (uV.trans E.later)))
  have B1 : (1:K) ∉ M := by
    intro h
    have e := (model 1).mp h
    norm_num [originalLobattoClockD] at e
  have B2 : (7/12:K) ∉ M := by
    intro h
    have e := (model (7/12)).mp h
    norm_num [originalLobattoClockD] at e
  let B : Finset K := insert (7/12) {1}
  have notB (x : K) (xm : x ∈ M) : x ∉ B := by
    intro h
    rcases Finset.mem_insert.mp h with eq|eq
    · exact B2 (eq ▸ xm)
    · exact B1 ((Finset.mem_singleton.mp eq) ▸ xm)
  have old : SharpClockMarkState A b w E.s M B T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix bs T.tied
    rwa [E.beforeLast,a1,a2] at st
  have new : SharpClockMarkState A b w E.t M (insert s B) T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix (bs.trans sT) T.tied
    rwa [E.afterLast,a1,a2] at st
  have scl (n : Fin 18) (nb : n ≤ cut) (H : K[X]) (h0 : H.eval 0=0)
      (x : K) (xm : x ∉ M) :
      blockMatch c (H.eval x • (1:Fin 18→K)) U x n.val := by
    by_cases z0 : x=0
    · rw [z0,h0,zero_smul]
      exact blockMatch_zero_read
    · exact blockMatch_smul_read _ (actual_qzero_nonmodel_constant_matches core (late.mono nb)
        Qzero z0 (fun r=>xm ((model _).mpr r)))
  let f := k • fixedRankTwoTailInput K
  let p := fixedRankTwoTailHead K
  have nd : f.natDegree ≤ 5 := (natDegree_smul_le _ _).trans (fixed_rank_two_quintic_degree _ _ _ _ _)
  have f0 : f.eval 0=0 := by
    dsimp only [f]
    rw [eval_smul,show (fixedRankTwoTailInput K).eval 0=0 from fixed_rank_two_quintic_origin _ _ _ _ _,smul_zero]
  have pB (x : K) (xb : x ∈ B) : p.eval x=0 := by
    rw [fixed_rank_two_tail_head_eval]
    rcases Finset.mem_insert.mp xb with h|h
    · rw [h]; norm_num
    · rw [Finset.mem_singleton.mp h]; norm_num
  have sC := sT.trans E.last
  have coverage : ∀ x : K,blockMatch c (evalNodes A f+weightedEval c w (-p)) U x E.s.val := by
    intro x
    apply (blockMatch_read_congr (w:=f.eval x • (1:Fin 18→K)+(-p.eval x) • w) (by
      intro i hi label
      simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply]
      change f.eval (c i)+(-p).eval (c i)*w i=
        (f.eval x • (1:Fin 18→K)) i+((-p.eval x) • w) i
      simp only [label,eval_neg,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one])).mpr
    by_cases xm : x ∈ M
    · obtain ⟨tie,vis⟩ := old.tied x xm (notB x xm)
      apply (blockMatch_two_feature_read_with_tie tie vis _ _).mpr
      have aux : f.eval x=(T.slope x)⁻¹*p.eval x := by
        dsimp only [f,p]
        rw [eval_smul,smul_eq_mul,(fixed_rank_two_tail_reads ((model _).mp xm)).1,weight x xm]
        ring
      rw [aux,mul_right_comm,inv_mul_cancel₀ (T.nz x xm),one_mul,add_neg_cancel]
    · have scalar := scl E.s sC f f0 x xm
      by_cases xb : x ∈ B
      · rwa [pB x xb,neg_zero,zero_smul,add_zero]
      · exact blockMatch_add_read scalar (blockMatch_smul_read _ (old.foreignFree x xb xm))
  have mask : MaskInvariant c U := clock_mask_invariant
    (fun _ hv=>sharp_raw_anchored_balanced_clock_invariant (Submodule.mem_map_of_mem hv))
  obtain ⟨correction,cU,repl⟩ := combine_all_physical_block_matches mask E.s.val coverage
  have original : LateAt E.s.val (evalNodes A f+weightedEval c w (-p)-correction) := by
    intro i early
    change (evalNodes A f+weightedEval c w (-p)) i-correction i=0
    rw [repl i early,sub_self]
  obtain ⟨G,d,e,scalar,u,uU,q,qd,trace⟩ :=
    actual_spread_grade_seven_paid_shadow strict ho f6 E.last E.lastStep.le late line head
      (nd.trans (by decide : 5 ≤ 6)) (by rw [natDegree_neg]; exact fixed_rank_two_tail_head_degree) cU original
  have G0 : G.eval 0=0 := by
    rw [scalar,eval_add,eval_add,eval_smul,eval_smul,eval_mul,sharp_terminal_polynomial_eval]
    simp [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have actualRead (x : K) :
      blockMatch c (G.eval x • (1:Fin 18→K)+(-q.eval x) • w) U x E.t.val := by
    refine ⟨u,uU,fun i hi atX=>?_⟩
    have tr := trace i hi
    change c i=x at atX
    change G.eval (c i)=u i+q.eval (c i)*w i at tr
    rw [atX] at tr
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    linear_combination -tr
  have qp (x : K) (xb : x ∈ insert s B) : q.eval x=0 := by
    have mix := actualRead x
    by_cases xm : x ∈ M
    · exact neg_eq_zero.mp ((new.completed x xm xb _ _ mix).2)
    · have sc := scl E.t E.last G G0 x xm
      by_contra bad
      have comb := blockMatch_sub_read sc mix
      have ee : (G.eval x • (1:Fin 18→K))-(G.eval x • (1:Fin 18→K)+(-q.eval x) • w)=
          q.eval x • w := by rw [neg_smul]; abel
      rw [ee] at comb
      exact (new.foreignMarked x xb xm) ((blockMatch_nonzero_smul_read bad).mp comb)
  have gr (x : K) (xm : x ∈ M) : G.eval x=(k*fixedRankTwoWeight x)*q.eval x := by
    have mix := actualRead x
    by_cases xb : x ∈ insert s B
    · rw [(new.completed x xm xb _ _ mix).1,qp x xb,mul_zero]
    · obtain ⟨tie,vis⟩ := new.tied x xm xb
      have eq := (blockMatch_two_feature_read_with_tie tie vis _ _).mp mix
      have rr : G.eval x*T.slope x=q.eval x := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using eq)
      have p := (eq_div_iff (T.nz x xm)).mpr rr
      rw [div_eq_mul_inv,weight x xm] at p
      exact p.trans (mul_comm _ _)
  let Kappa := (175/528:K)+e*(22/7)*k⁻¹
  have modelRead (x : K) (xm : x ∈ M) :
      q.eval x=Kappa*(x-1)-3*(x-1)*(x-7/12)^2 := by
    have xr := (model x).mp xm
    have x0 : x ≠ 0 := by
      intro eq
      rw [eq] at xr
      norm_num [originalLobattoClockD] at xr
    have U0 : fixedRankTwoWeight x ≠ 0 := mul_ne_zero (pow_ne_zero 2 x0)
      (fixed_completion_D_simple x ((fixed_completion_D_is_original_root x).mpr xr))
    apply mul_left_cancel₀ (mul_ne_zero k0 U0)
    rw [←gr x xm,scalar]
    have ac : (((X-1)*sharpTerminalPolynomial):K[X]).eval x=0 := by
      rw [eval_mul,sharp_terminal_polynomial_eval,xr,mul_zero,mul_zero]
    have ar : (primitive (sharpTerminalPolynomial (K:=K))).eval x=
        fixedRankTwoWeight x*((22/7)*(x-1)) :=
      fixed_rank_two_terminal_primitive_ratio xr
    simp only [f,map_smul,eval_add,eval_smul,smul_eq_mul,ac,mul_zero,add_zero,ar,
      (fixed_rank_two_tail_reads xr).2]
    dsimp only [Kappa]
    field_simp [k0] <;> ring
  have s1 : s ≠ 1 := by simpa only [a1] using E.thirdDifferent.1
  have s2 : s ≠ 7/12 := by simpa only [a2] using E.thirdDifferent.2
  have second : q.eval (7/12)=0 :=
    qp _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  exact fixed_rank_two_paid_cubic_false M five qd Kappa s s1 s2 modelRead second
    (qp _ (Finset.mem_insert_self _ _))

#print axioms actual_spread_qzero_rank_two_empty_opening_base_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
