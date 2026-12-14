module

public import AuditCenterActual
public import AuditSDIRK8CenterTap
public import AuditSDIRK8ClockDistinct
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessConstruct
public import RKCert.ReviewedNative.SDIRK8CenterModel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! The physical center comparison, conditional only on the shared packet
moments and four scalar gates. No direct enumeration of the words. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (clocks vecAt ell f z eval_read_horner eval_qsub eval_qscale eval_rat_singleton)
open IntegerPolyRootReplay.RationalResidue
open RKResearch.Certified.SDIRK8WordPackets
open scoped Matrix

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

variable {K : Type*} [Field K] [CharZero K] {y : K}

private theorem center_opening (root : IntegerPolyRootReplay.eval P y = 0) (j : Fin 4) :
    let x := qEval (vecAt clocks j.val) y
    let g := qEval (vecAt selectedDefect j.val) y
    liftF x g = 0 ∧ liftG (qEval aSeed y) x g = 0 := by
  dsimp only
  refine Fin.lastCases ?_ (fun i => ?_) j
  · let a := qEval aSeed y
    let g := qEval (vecAt selectedDefect 3) y
    change liftF a g = 0 ∧ liftG a a g = 0
    have paid := eval_ell_mul_opening_defect root
    rw [ell, eval_qsub root, eval_qscale, eval_read_horner root] at paid
    simp only [f, List.map_cons, List.map_nil, DirectedRatBox.horner, eval_rat_singleton,
      Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, mul_zero, add_zero] at paid
    constructor
    · rw [liftF, paid]
      ring
    · rw [liftG, sub_self, zero_mul]
  · have hx : qEval (vecAt clocks i.val) y = ((![1,4,7] : Fin 3 → ℚ) i : K) := by
      fin_cases i <;> exact eval_rat_singleton _ _
    have hg : qEval (vecAt selectedDefect i.val) y = ((![1,-2,11/5] : Fin 3 → ℚ) i : K) := by
      have slot := selectedDefect_at_opening i.castSucc
      rw [Fin.val_castSucc] at slot
      rw [slot]
      fin_cases i <;> exact eval_rat_singleton _ _
    rw [Fin.val_castSucc, hx, hg]
    fin_cases i <;> norm_num [liftF, liftG, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]

private theorem center_separation (root : IntegerPolyRootReplay.eval P y = 0) :
    let m := qEval mSeed y
    9*(m-qEval aSeed y)*(m-1)*(m-4)*(m-7) ≠ 0 := by
  let m := qEval mSeed y
  have sep (i : Fin 10) (h : (4 : Fin 10) ≠ i) :
      m - qEval (vecAt clocks i.val) y ≠ 0 :=
    sub_ne_zero.mpr ((eval_selected_clock_injective root).ne h)
  have h : 9*(m-qEval aSeed y)*(m-qEval [1] y)*(m-qEval [4] y)*(m-qEval [7] y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sep 3 (by decide)))
      (sep 0 (by decide))) (sep 1 (by decide))) (sep 2 (by decide))
  simpa only [m, eval_rat_singleton, Rat.cast_one, Rat.cast_ofNat] using h

/-- The remaining physical center test expected by the end-packet reader.
The last three equations are the determinant, alignment and defect-free
pivot; no arithmetic assumption about the unknown matrix entries occurs. -/
theorem eval_selected_center_match_of_gates (root : IntegerPolyRootReplay.eval P y = 0) :
    let x (i : Fin 10) := qEval (vecAt clocks i.val) y
    let g (i : Fin 10) := qEval (vecAt selectedDefect i.val) y
    let a := qEval aSeed y
    let m := qEval mSeed y
    let ξ := qEval xiSeed y
    let A := gapFF (qEval z y)
    let D := gapFG (qEval z y) a
    let C := gapGG (qEval z y) a
    PacketMoments (b y) x g (qEval z y) →
    A ≠ 0 → A*C = D^2 → A*liftG a m (g 4) = D*liftF m (g 4) →
    (5*A*(m-a)+D*((17/6)*m-9))^2 = ξ*A*(9*(m-a)*(m-1)*(m-4)*(m-7))^2 →
    CenterMatch (B y) (b y) x g a := by
  intro x g a m ξ A D C M hA det align pivot
  have vanish (i : Bool) (k : Fin 10) (hk : k.val < 4) : lift x g a i k = 0 := by
    have h := center_opening root ⟨k.val, hk⟩
    cases i
    · exact h.1
    · exact h.2
  obtain ⟨ff, fg, gg⟩ := center_outer A D C a m (g 4) ξ
    (center_separation root) hA det align pivot
  have outer (i j : Bool) :
      centerGap (qEval z y) a i j = ξ * lift x g a i 4 * lift x g a j 4 := by
    cases i <;> cases j
    · exact ff
    · exact fg
    · exact fg.trans (mul_right_comm _ _ _)
    · exact gg
  intro i j
  let w := read (b y) (lift x g a i) (lift x g a j)
  have physical : read (b y) (lift x g a i) (B y *ᵥ lift x g a j) - w =
      ξ * lift x g a i 4 * lift x g a j 4 :=
    eval_selected_center_pairing root _ _ (vanish i) (vanish j)
  have model : read (b y) (lift x g a i) (fun k => primitiveLift a j (x k)) - w =
      ξ * lift x g a i 4 * lift x g a j 4 :=
    (M.center_model a i j).trans (outer i j)
  simpa only [sub_add_cancel] using congrArg (fun t : K => t+w) (physical.trans model.symm)

/-- At any selector root the center comparison follows from shared packet
moments. The four scalar residuals are no longer hypotheses. -/
theorem eval_selected_center_match (root : IntegerPolyRootReplay.eval P y = 0)
    (M : PacketMoments (b y) (fun i => qEval (vecAt clocks i.val) y)
      (fun i => qEval (vecAt selectedDefect i.val) y) (qEval z y)) :
    CenterMatch (B y) (b y) (fun i => qEval (vecAt clocks i.val) y)
      (fun i => qEval (vecAt selectedDefect i.val) y) (qEval aSeed y) := by
  obtain ⟨hA, det, align, pivot⟩ := CenterRank.eval_center root
  exact eval_selected_center_match_of_gates root M hA det align pivot

#print axioms eval_selected_center_tap
#print axioms eval_selected_center_pairing
#print axioms eval_selected_center_match

end RKResearch.Certified.SDIRK8ACWordWitness
