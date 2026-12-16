module

public import RKCert.ReviewedNative.Chronological.ComplementaryPath
public import RKCert.ReviewedNative.Chronological.DIRKWordTwoSlackLedger
import RKCert.ReviewedNative.Chronological.DIRKWordThirdGainClosed
import RKCert.ReviewedNative.ComplementaryRankMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Complementary paths with native one-grade and solo two-grade payments -/

namespace RKResearch.Certified.Graded.Chronological

/-- The five moves still spend disjoint intervals on each physical flag. -/
inductive DirkTwoSlackMove where
  | front
  | rear
  | pair
  | frontTwo
  | rearTwo

/-- Only individual gains; the joint grade-six scheduled credit is not
a one-grade move. Above grade seventeen the threshold drops by three. -/
def dirkTwoSlackPathLayer (j : ℕ) : ℕ :=
  if j<3 then 0 else if j<8 then 1 else if j<18 then 2 else dirkPathLayer (j+3)

def dirkTwoSlackSinglePaid (j : ℕ) : Bool :=
  let k := dirkTwoSlackPathLayer j
  decide (k = 0 ∨ (0 < k ∧ 3 ≤ j ∧ dirkTwoSlackRankThreshold k ≤ j))

/-- Solo moves use the global nullity debit, simultaneous moves get a
separate debit. The ordinary paired word-order guard is unchanged. -/
def DirkTwoSlackMove.payment (p z square : ℕ) : DirkPathPayment DirkTwoSlackMove where
  frontWidth
    | .front => 1
    | .rear | .rearTwo => 0
    | .pair | .frontTwo => 2
  rearWidth
    | .rear => 1
    | .front | .frontTwo => 0
    | .pair | .rearTwo => 2
  credit
    | .front, i, _ => dirkTwoSlackPathLayer (i+1)
    | .rear, _, j => dirkTwoSlackPathLayer j
    | .pair, i, j => i+j-square
    | .frontTwo, i, _ => i+1-z
    | .rearTwo, _, j => j-1-z
  paid
    | .front, i, _ => dirkTwoSlackSinglePaid (i+1)
    | .rear, _, j => dirkTwoSlackSinglePaid j
    | .pair, i, j => DirkChargeMove.pair.paid p square i j
    | .frontTwo, i, _ => decide (2*i+2 ≤ p ∧ z ≤ i+1)
    | .rearTwo, _, j => decide (2*(j-2)+2 ≤ p ∧ z ≤ j-1)

/-- Evaluate a fixed mixed path, without searching the grid. -/
def complementaryTwoSlackPathCredit (p z square : ℕ) : List DirkTwoSlackMove → ℕ → ℕ → Option ℕ :=
  (DirkTwoSlackMove.payment p z square).creditTo (p/2,1+p%2)

end RKResearch.Certified.Graded.Chronological

namespace RKResearch.Certified.Graded

open Chronological Module Reverse
open scoped Matrix

variable {K : Type*} [Field K] {s p z square : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private noncomputable abbrev F (A : Matrix (Fin s) (Fin s) K) (j : ℕ) := finrank K (acWordZeroSpace A j)
private noncomputable abbrev R (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (j : ℕ) :=
  finrank K (reverseWordDefect A b j)

private theorem local_two_slack_gain [IsAlgClosed K]
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) {j : ℕ}
    (cap : j ≤ p/2) (paid : dirkTwoSlackSinglePaid j=true) :
    F A (j-1)+dirkTwoSlackPathLayer j ≤ F A j ∧ R A b (j-1)+dirkTwoSlackPathLayer j ≤ R A b j := by
  have kPaid : dirkTwoSlackPathLayer j = 0 ∨ (0 < dirkTwoSlackPathLayer j ∧
      3 ≤ j ∧ dirkTwoSlackRankThreshold (dirkTwoSlackPathLayer j) ≤ j) := of_decide_eq_true paid
  rcases kPaid with zero | ⟨pos,low,act⟩
  · rw [zero, Nat.add_zero, Nat.add_zero]
    refine ⟨Submodule.finrank_mono (acWordZeroSpace_mono A (Nat.sub_le _ _)), ?_⟩
    rcases j with _ | (_ | j)
    · exact le_rfl
    · exact Submodule.finrank_mono (show (⊥ : Submodule K (Fin s → K)) ≤ _ from bot_le)
    · exact Submodule.finrank_mono (adjointFlag_le_succ (monomialCredit A b) j)
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j=n+2 := ⟨j-2,by omega⟩
    have gain := dirk_two_slack_rank_step_of_rules ha ho
      (fun _ => dirk_third_gain18_rule_alg_closed K) (dirk_two_slack_last_exits_alg_closed K) pos cap act
    have pred : n+2-1=n+1 := by omega
    rw [pred]
    exact gain

private theorem two_slack_move_gain [IsAlgClosed K]
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (kernel : finrank K (volterra A).ker ≤ z)
    (joint : ∀ {i r : ℕ}, i+r+max i r+2 ≤ p →
      F A i+R A b r+i+r+2 ≤ F A (i+2)+R A b (r+2)+square)
    {i j : ℕ} (high : j ≤ (p-1)/2) (m : DirkTwoSlackMove)
    (fu : i+(DirkTwoSlackMove.payment p z square).frontWidth m ≤ p/2)
    (rl : 1+p%2+(DirkTwoSlackMove.payment p z square).rearWidth m ≤ j)
    (paid : (DirkTwoSlackMove.payment p z square).paid m i j=true) :
    F A i+R A b (j-(DirkTwoSlackMove.payment p z square).rearWidth m)+(DirkTwoSlackMove.payment p z square).credit m i j ≤
      F A (i+(DirkTwoSlackMove.payment p z square).frontWidth m)+R A b j := by
  cases m with
  | front =>
    change i+1 ≤ p/2 at fu
    have gain := (local_two_slack_gain ho ha fu paid).1
    change F A i+R A b j+dirkTwoSlackPathLayer (i+1) ≤ F A (i+1)+R A b j
    rw [Nat.add_sub_cancel] at gain
    omega
  | rear =>
    have gain := (local_two_slack_gain ho ha (by omega : j ≤ p/2) paid).2
    change F A i+R A b (j-1)+dirkTwoSlackPathLayer j ≤ F A i+R A b j
    omega
  | pair =>
    obtain ⟨pay, amount⟩ : i+(j-2)+max i (j-2)+2 ≤ p ∧ square ≤ i+j := of_decide_eq_true paid
    change F A i+R A b (j-2)+(i+j-square) ≤ F A (i+2)+R A b j
    change 1+p%2+2 ≤ j at rl
    have gain := joint pay
    rw [show j-2+2=j by omega] at gain
    omega
  | frontTwo =>
    obtain ⟨pay,_⟩ : 2*i+2 ≤ p ∧ z ≤ i+1 := of_decide_eq_true paid
    have gain := ho.forward_two_grade_step_of_kernel_budget pay kernel
    change F A i+(i+1-z) ≤ F A (i+2) at gain
    change F A i+R A b j+(i+1-z) ≤ F A (i+2)+R A b j
    omega
  | rearTwo =>
    obtain ⟨pay,amount⟩ : 2*(j-2)+2 ≤ p ∧ z ≤ j-1 := of_decide_eq_true paid
    have gain := ho.reverse_two_grade_debit_of_kernel_budget pay kernel
    change 1+p%2+2 ≤ j at rl
    rw [show j-2+2=j by omega] at gain
    change R A b (j-2)+(j-2)+1 ≤ R A b j+z at gain
    change F A i+R A b (j-2)+(j-1-z) ≤ F A i+R A b j
    omega

private theorem stages_of_two_slack_path_closed [IsAlgClosed K]
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (kernel : finrank K (volterra A).ker ≤ z)
    (joint : ∀ {i r : ℕ}, i+r+max i r+2 ≤ p →
      F A i+R A b r+i+r+2 ≤ F A (i+2)+R A b (r+2)+square)
    {moves : List DirkTwoSlackMove} {g : ℕ}
    (verify : complementaryTwoSlackPathCredit p z square moves 2 ((p-1)/2)=some g) :
    (p-1)/2+2+g ≤ s := by
  have h := ho.dirk_stages_of_local_charge_prefix ha hp (DirkTwoSlackMove.payment p z square)
    (two_slack_move_gain ho ha kernel joint) (stop:=(p/2,1+p%2)) (finish:=0)
    le_rfl ⟨le_rfl,by omega⟩ (by rw [Nat.add_zero]) verify
  simpa only [Nat.add_zero] using h

private theorem triangular_map {L : Type*} [Field L]
    (ha : A.IsLowerTriangular) (f : K →+* L) : (A.map f).IsLowerTriangular := by
  intro i j ij
  change f (A i j)=0
  rw [ha ij,map_zero]

/-- Replay any mixed path with actual Volterra kernel and cut-square
budgets. Both budgets are preserved in the algebraic closure used
to pay the two-slack single-grade gains. -/
theorem HasACWordOrder.dirk_stages_of_square_two_slack_path
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (kernel : finrank K (volterra A).ker ≤ z)
    (budget : ∀ t ≤ s, s ≤ square+volterraCutSquareRank A t)
    {moves : List DirkTwoSlackMove} {g : ℕ}
    (verify : complementaryTwoSlackPathCredit p z square moves 2 ((p-1)/2)=some g) :
    (p-1)/2+2+g ≤ s := by
  let f := algebraMap K (AlgebraicClosure K)
  have tri := triangular_map ha f
  obtain ⟨sameKer,sameSquares⟩ := volterra_rank_budgets_map f A
  have cuts (t : ℕ) (ht : t ≤ s) : s ≤ square+volterraCutSquareRank (A.map f) t := by
    rw [sameSquares]
    exact budget t ht
  exact stages_of_two_slack_path_closed (ho.map f) tri hp (sameKer.le.trans kernel)
    (fun pay => (ho.map f).complementary_two_grade_step_of_square_budget tri pay cuts) verify

/-- The same numerical and local path worker when only the number of
zero diagonal sites is supplied. No separate square or kernel premise. -/
theorem HasACWordOrder.dirk_stages_of_zero_sites_two_slack_path
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (zeros : (zeroDiagonalSites A Finset.univ).card ≤ z)
    {moves : List DirkTwoSlackMove} {g : ℕ}
    (verify : complementaryTwoSlackPathCredit p z z moves 2 ((p-1)/2)=some g) :
    (p-1)/2+2+g ≤ s := by
  let f := algebraMap K (AlgebraicClosure K)
  have tri := triangular_map ha f
  have same : zeroDiagonalSites (A.map f) Finset.univ = zeroDiagonalSites A Finset.univ := by
    ext i
    simp only [mem_zeroDiagonalSites_iff, Finset.mem_univ, true_and, Matrix.map_apply]
    rw [← map_zero f, f.injective.eq_iff]
  have cap : (zeroDiagonalSites (A.map f) Finset.univ).card ≤ z := by
    rw [same]
    exact zeros
  exact stages_of_two_slack_path_closed (ho.map f) tri hp
    ((volterra_finrank_ker_le_zeroDiagonalSites tri).trans cap)
    (fun pay => ((ho.map f).complementary_two_grade_step tri pay).trans (Nat.add_le_add_left cap _)) verify

end RKResearch.Certified.Graded
