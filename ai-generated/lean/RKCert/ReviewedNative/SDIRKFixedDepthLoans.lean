module

public import RKCert.ReviewedNative.SDIRKFixedDepthEntry
public import RKCert.ReviewedNative.SDIRKYoungestLoans
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! # Capacity and no re-entry for the fixed-depth copy-only role

The clock labels are indexed by the actual protected births. The reserve
and suffix inequalities do not choose new clock values.
-/

namespace RKResearch.Certified.SDIRKReusableCohorts

open scoped Matrix BigOperators

/-- The number of copy-only marks at birth `n`: the ceiling of `n/(L-1)`. -/
def fixedDepthCopyMarks (L n : ℕ) : ℕ := (n+(L-1)-1)/(L-1)

/-- The two disjoint sample-only banks have sizes 2 and 2(L+1). -/
def fixedDepthSampleMarks (L : ℕ) : ℕ := 2+2*(L+1)

/-- The first lift with a full window of L−1 earlier births. -/
def fixedDepthFirstLoan (L : ℕ) : ℕ := fixedDepthIndex L+(L-1)

/-- There is no loan in warmup. Afterwards every designated slot
not reserved for a fresh role is a literal copy. -/
def fixedDepthCopyDemand (L n : ℕ) : ℕ :=
  if n < fixedDepthFirstLoan L then 0
  else n-(fixedDepthCopyMarks L n+fixedDepthSampleMarks L)

/-- Only the last L−1 births are eligible in steady state. The warmup
loan window is empty. -/
def fixedDepthLoanCut (L n : ℕ) : ℕ :=
  if n < fixedDepthFirstLoan L then n else n-(L-1)

private theorem copyMarks_mono (L : ℕ) : Monotone (fixedDepthCopyMarks L) := by
  intro n m nm
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right nm _) _)

private theorem copyMarks_paid {L n : ℕ} (big : 10≤L) :
    n≤fixedDepthCopyMarks L n*(L-1) :=
  (Nat.le_mul_iff_le_left (by omega)).2 le_rfl

/-- The written ceiling count is literally the entry cohort's copy role. -/
theorem fixedDepthCopyMarks_entry {L : ℕ} (big : 10≤L) :
    fixedDepthCopyMarks L (fixedDepthIndex L)=2*L+3 := by
  apply (Nat.div_eq_iff (by omega : 0<L-1)).2
  unfold fixedDepthIndex
  rw [Nat.mul_sub_left_distrib]
  simp only [Nat.mul_one,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem roleRoom {L n : ℕ} (big : 10≤L) (started : fixedDepthIndex L≤n) :
    fixedDepthCopyMarks L n+fixedDepthSampleMarks L<n := by
  have full : (L-1)*fixedDepthCopyMarks L n≤n+(L-1)-1 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have small := (Nat.mul_le_mul_right (fixedDepthCopyMarks L n)
    (show 2≤L-1 by omega)).trans full
  have square := Nat.mul_le_mul_right L big
  unfold fixedDepthIndex at started
  unfold fixedDepthSampleMarks
  omega

/-- The two fresh roles and all loans fit in the designated `n` slots;
the three spare slots need not be marked. -/
theorem fixedDepthCopyDemand_add_marks_le {L n : ℕ} (big : 10≤L)
    (started : fixedDepthIndex L≤n) :
    fixedDepthCopyDemand L n+fixedDepthCopyMarks L n+fixedDepthSampleMarks L≤n := by
  have room := roleRoom big started
  unfold fixedDepthCopyDemand
  split <;> omega

/-- In steady state the actual fresh count is the two roles plus
exactly three spare slots. -/
theorem fixedDepthFresh_eq_of_steady {L n : ℕ} (big : 10≤L)
    (steady : fixedDepthFirstLoan L≤n) :
    n+3-fixedDepthCopyDemand L n=fixedDepthCopyMarks L n+fixedDepthSampleMarks L+3 := by
  have starts : fixedDepthIndex L≤n := (Nat.le_add_right _ _).trans steady
  have room := roleRoom big starts
  rw [fixedDepthCopyDemand,ite_eq_right (Nat.not_lt.mpr steady)]
  omega

/-- The actual eligible inventory covers the demand, including the
zero-demand warmup. -/
theorem fixedDepthLoan_capacity {L n : ℕ} (big : 10≤L) :
    fixedDepthCopyDemand L n ≤
      PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthLoanCut L n) n := by
  by_cases warm : n<fixedDepthFirstLoan L
  · simp [fixedDepthCopyDemand,warm]
  · rw [fixedDepthCopyDemand,ite_eq_right warm,fixedDepthLoanCut,ite_eq_right warm]
    let lo := n-(L-1)
    change n-(fixedDepthCopyMarks L n+fixedDepthSampleMarks L) ≤
      ∑ m ∈ Finset.Ico lo n, fixedDepthCopyMarks L m
    have nlarge : L-1≤n := (Nat.le_add_left _ _).trans (Nat.le_of_not_gt warm)
    have enough : n-(fixedDepthCopyMarks L n+fixedDepthSampleMarks L)≤lo := by
      unfold fixedDepthSampleMarks lo
      omega
    have every : ∑ _m ∈ Finset.Ico lo n, fixedDepthCopyMarks L lo ≤
        ∑ m ∈ Finset.Ico lo n, fixedDepthCopyMarks L m :=
      Finset.sum_le_sum (fun _ mem => copyMarks_mono L (Finset.mem_Ico.mp mem).1)
    rw [Finset.sum_const_nat (fun _ _ => rfl),Nat.card_Ico,
      show n-lo=L-1 by dsimp [lo]; omega,Nat.mul_comm] at every
    exact enough.trans ((copyMarks_paid big).trans every)

/-- Absolute ordinal of the oldest loan at a lift (also defined for
an empty loan). Birth-local labels themselves are not renamed. -/
def fixedDepthLoanLeft (L n : ℕ) : ℕ :=
  PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthIndex L) n -
    fixedDepthCopyDemand L n

/-- Absolute ordinals of the loans at a lift, in the copy-only role. -/
def fixedDepthLoanOrdinals (L n : ℕ) : Finset ℕ :=
  Finset.Ico (fixedDepthLoanLeft L n)
    (PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthIndex L) n)

private theorem loanLeft_step {L n : ℕ} (big : 10≤L) (steady : fixedDepthFirstLoan L≤n) :
    fixedDepthLoanLeft L n≤fixedDepthLoanLeft L (n+1) := by
  have starts : fixedDepthIndex L≤n := (Nat.le_add_right _ _).trans steady
  have step : PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthIndex L) (n+1) =
      PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthIndex L) n +
        fixedDepthCopyMarks L n :=
    Finset.sum_Ico_succ_top starts (fixedDepthCopyMarks L)
  have count : fixedDepthCopyMarks L n≤fixedDepthCopyMarks L (n+1) :=
    copyMarks_mono L (Nat.le_succ n)
  have positive : 0<fixedDepthCopyMarks L n := by
    have age : L-1≤n := (Nat.le_add_left _ _).trans steady
    exact Nat.div_pos (by omega : L-1≤n+(L-1)-1) (by omega)
  have growth : fixedDepthCopyDemand L (n+1)≤fixedDepthCopyDemand L n+1 := by
    rw [fixedDepthCopyDemand,ite_eq_right (Nat.not_lt.mpr (steady.trans (Nat.le_succ _))),
      fixedDepthCopyDemand,ite_eq_right (Nat.not_lt.mpr steady)]
    omega
  unfold fixedDepthLoanLeft
  omega

/-- No copy-only label can re-enter the borrowed suffix. An already
born label used at the later lift was present at the earlier steady
lift. This also applies to warmup labels at the first steady lift. -/
theorem fixedDepthLoan_before_of_later {L a b j : ℕ} (big : 10≤L)
    (steady : fixedDepthFirstLoan L≤a) (order : a≤b)
    (born : j < PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthIndex L) a)
    (later : j∈fixedDepthLoanOrdinals L b) :
    j∈fixedDepthLoanOrdinals L a := by
  have left := monotoneOn_nat_Ici_of_le_succ (fun _ => loanLeft_step big)
    steady (steady.trans order) order
  exact Finset.mem_Ico.mpr ⟨left.trans (Finset.mem_Ico.mp later).1,born⟩

variable {K : Type*} [Field K]

/-- The first actual copy-only history is pulled directly from the
existing full entry cohort. Neither sample bank is used in this role. -/
def FixedDepthEntry.copyHistory {p L extra : ℕ} (E : FixedDepthEntry K p L extra)
    (big : 10≤L) :
    PlacedHistory E.A (fixedDepthIndex L) (fixedDepthIndex L+1)
      (fixedDepthCopyMarks L) (fun m => m+L+2) :=
  PlacedHistory.singleton (E.cohort.restrict
    ⟨fun i => Sum.inl (i.cast (fixedDepthCopyMarks_entry big)),
      fun _ _ eq => Fin.cast_injective _ (Sum.inl.inj eq)⟩)

/-- Capacity and grade coverage now give actual loans for a fixed-depth
lift. The ordinals of the selected clock owners are precisely the
suffix used by the no-re-entry theorem. `P.owned` still identifies each
exact previously placed stage and clock in the old tableau. -/
theorem PlacedHistory.exists_fixedDepth_loans {L n old : ℕ}
    {A : Matrix (Fin old) (Fin old) K}
    (H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun m => m+L+2))
    (big : 10≤L) (started : fixedDepthIndex L≤n) :
    ∃ cutStart : fixedDepthIndex L≤fixedDepthLoanCut L n,
      ∃ P : H.YoungestLoans (fixedDepthLoanCut L n) (fixedDepthCopyDemand L n) (n+2) cutStart,
        ∀ i, (PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthIndex L) (P.pick i).1.val +
              (P.pick i).2.val) ∈ fixedDepthLoanOrdinals L n := by
  have cutEnds : fixedDepthLoanCut L n≤n := by
    unfold fixedDepthLoanCut
    split <;> omega
  have cutStart : fixedDepthIndex L≤fixedDepthLoanCut L n := by
    unfold fixedDepthLoanCut
    split
    · exact started
    · unfold fixedDepthFirstLoan at *
      omega
  have covered (m : ℕ) (mem : m∈Finset.Ico (fixedDepthLoanCut L n) n) : n+2≤m+L+2 := by
    have loc := Finset.mem_Ico.mp mem
    unfold fixedDepthLoanCut at loc
    split at loc <;> omega
  have cap := fixedDepthLoan_capacity (n:=n) big
  obtain ⟨P⟩ := H.exists_youngest_loans cutStart cutEnds covered cap
  have fullCap : fixedDepthCopyDemand L n ≤
      PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthIndex L) n := by
    apply cap.trans
    unfold PlacedHistory.loanOffset
    rw [← Finset.sum_Ico_consecutive (fixedDepthCopyMarks L) cutStart cutEnds]
    exact Nat.le_add_left _ _
  refine ⟨cutStart,P,fun i => ?_⟩
  rw [P.ordinal i, fixedDepthLoanOrdinals, fixedDepthLoanLeft, Finset.mem_Ico]
  have bound := i.isLt
  omega

end RKResearch.Certified.SDIRKReusableCohorts
