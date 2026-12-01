module
public import ERK12QZeroSquareEvalTransfer
public import ERK12WidthEighteenGaussIntervalSound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open WidthEighteen
noncomputable section

def RealHolds (A : Interval) (x : ℝ) : Prop :=
  (A.lo:ℝ) ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ (A.hi:ℝ)

def realOps : Ops ℝ := ⟨fun z=>z, (·+·), Neg.neg, (·*·)⟩

theorem scale_pos_int : 0 < scale := by decide

theorem scale_pos_real : 0 < (scale:ℝ) := by exact_mod_cast scale_pos_int

theorem real_holds_int (n : Int) : RealHolds (Interval.ofInt n) (n:ℝ) := by
  simp [RealHolds,Interval.ofInt,Int.cast_mul]

theorem real_holds_add {A B : Interval} {x y : ℝ}
    (Ax : RealHolds A x) (By : RealHolds B y) :
    RealHolds (Interval.add A B) (x+y) := by
  unfold RealHolds Interval.add
  simp only [Int.cast_add,mul_add]
  exact ⟨add_le_add Ax.1 By.1,add_le_add Ax.2 By.2⟩

theorem real_holds_neg {A : Interval} {x : ℝ} (Ax : RealHolds A x) :
    RealHolds (Interval.neg A) (-x) := by
  unfold RealHolds Interval.neg
  simp only [Int.cast_neg,mul_neg]
  exact ⟨neg_le_neg Ax.2,neg_le_neg Ax.1⟩

private def ambient (A : Interval) : GaussIntervals.I := ⟨A.lo,A.hi,scale⟩

private theorem ambient_paid {A : Interval} {x : ℝ} (h : RealHolds A x) :
    GaussIntervals.Holds (ambient A) x := ⟨scale_pos_real,h.1,h.2⟩

/-- Floor the lower endpoint and ceil the upper endpoint at the
same scale after taking all four exact corners. No truncation to
machine integers enters this round-down/round-up proof. -/
theorem real_holds_mul {A B : Interval} {x y : ℝ}
    (Ax : RealHolds A x) (By : RealHolds B y) :
    RealHolds (Interval.mul A B) (x*y) := by
  let p := min (min (A.lo*B.lo) (A.lo*B.hi)) (min (A.hi*B.lo) (A.hi*B.hi))
  let q := max (max (A.lo*B.lo) (A.lo*B.hi)) (max (A.hi*B.lo) (A.hi*B.hi))
  have pay := GaussIntervals.mul_holds (ambient_paid Ax) (ambient_paid By)
  have pLower : (p:ℝ) ≤ (scale:ℝ)*((scale:ℝ)*(x*y)) := by
    simpa only [ambient,GaussIntervals.mul,p,Int.cast_mul,mul_assoc] using pay.lower
  have qUpper : (scale:ℝ)*((scale:ℝ)*(x*y)) ≤ (q:ℝ) := by
    simpa only [ambient,GaussIntervals.mul,q,Int.cast_mul,mul_assoc] using pay.upper
  have s := ne_of_gt scale_pos_int
  have iLower : scale*(p/scale) ≤ p := Int.mul_ediv_self_le s
  have iUpper : q ≤ scale*(-((-q)/scale)) := by
    have z : scale*((-q)/scale) ≤ -q := Int.mul_ediv_self_le s
    rw [mul_neg]
    simpa only [neg_neg] using neg_le_neg z
  have lowCast : (scale:ℝ)*((p/scale:Int):ℝ) ≤ (p:ℝ) := by exact_mod_cast iLower
  have highCast : (q:ℝ) ≤ (scale:ℝ)*((-((-q)/scale):Int):ℝ) := by exact_mod_cast iUpper
  change ((p/scale:Int):ℝ) ≤ (scale:ℝ)*(x*y) ∧
    (scale:ℝ)*(x*y) ≤ ((-((-q)/scale):Int):ℝ)
  exact ⟨le_of_mul_le_mul_left (lowCast.trans pLower) scale_pos_real,
    le_of_mul_le_mul_left (qUpper.trans highCast) scale_pos_real⟩

theorem interval_real_agreement : OpsAgreement Interval.ops realOps RealHolds :=
  ⟨real_holds_int,@real_holds_add,@real_holds_neg,@real_holds_mul⟩

theorem away_ne_zero {A : Interval} {x : ℝ} (Ax : RealHolds A x)
    (away : A.away=true) : x≠0 := by
  intro z
  have lo : (A.lo:ℝ) ≤ 0 := by simpa [z] using Ax.1
  have hi : (0:ℝ) ≤ (A.hi:ℝ) := by simpa [z] using Ax.2
  have il : A.lo ≤ 0 := by exact_mod_cast lo
  have ih : 0 ≤ A.hi := by exact_mod_cast hi
  simp [Interval.away,not_lt_of_ge il,not_lt_of_ge ih] at away

/-- Individual portable Boolean receipts imply the two actual
nonzero real determinants on any roots lying in those boxes. -/
theorem scaled_box_rank_nonzero (early : Bool) {Z : Nat → ℝ}
    (clock : ∀ i,RealHolds (fineBox i) (Z i)) (a b : Nat)
    (pass : checkPair early a b=true) :
    (rankData realOps early Z a b).1≠0 ∧
      (rankData realOps early Z a b).2≠0 := by
  have h := interval_real_agreement.rankData_agree early clock a b
  have bs : (rankData Interval.ops early fineBox a b).1.away=true ∧
      (rankData Interval.ops early fineBox a b).2.away=true := Bool.and_eq_true_iff.mp pass
  exact ⟨away_ne_zero h.1 bs.1,away_ne_zero h.2 bs.2⟩

#print axioms real_holds_mul
#print axioms scaled_box_rank_nonzero

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
