module

public import RKCert.ReviewedNative.SDIRKFixedDepthSteadyAppend
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! # Earlier placed copy clocks certify the actual steady-fold loans -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail
open scoped Matrix

theorem fixedDepthCopyTotal_le {L m n : ℕ} (first : fixedDepthIndex L≤m) (step : m≤n) :
    fixedDepthCopyTotal L m≤fixedDepthCopyTotal L n := by
  have mass : fixedDepthCopyTotal L m+PlacedHistory.loanOffset (fixedDepthCopyMarks L) m n =
      fixedDepthCopyTotal L n := Finset.sum_Ico_consecutive _ first step
  omega

/-- Owner ordinal, independent of any later choice of an actual
physical loan. Its value is unchanged under extensions of the history. -/
def fixedDepthCopyOrdinal {L m n : ℕ} (first : fixedDepthIndex L≤m) (time : m<n)
    (i : Fin (fixedDepthCopyMarks L m)) : Fin (fixedDepthCopyTotal L n) :=
  ⟨fixedDepthCopyTotal L m+i.val, by
    have addBirth : fixedDepthCopyTotal L (m+1) =
        fixedDepthCopyTotal L m+fixedDepthCopyMarks L m :=
      Finset.sum_Ico_succ_top first (fixedDepthCopyMarks L)
    exact (Nat.add_lt_add_left i.isLt _).trans_le
      (addBirth.symm.le.trans (fixedDepthCopyTotal_le (first.trans (Nat.le_succ m)) (Nat.succ_le_of_lt time)))⟩

variable {K : Type*} [Field K]

/-- Paid past A choices, attached to their exact placed owner clock.
The past clock map is indexed by the absolute ordinal used when each
younger A clock was selected; its source is not re-solved. -/
structure FixedDepthCopyClockAudit {old L n : ℕ} {A : Matrix (Fin old) (Fin old) K}
    (H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun m => m+L+2))
    (N : ℕ) (noncopy : ∀ m, Fin (fixedDepthNoncopySlots L m) → K) where
  clockMap : Fin (fixedDepthCopyTotal L n) → K
  clockAt : ∀ m (fm : fixedDepthIndex L≤m) (lm : m<n) i,
    (H.birth m fm lm).clock i = clockMap (fixedDepthCopyOrdinal fm lm i)
  distinctAtBirth : ∀ m (fm : fixedDepthIndex L≤m) (lm : m<n),
    Function.Injective (H.birth m fm lm).clock
  offPins : ∀ m (fm : fixedDepthIndex L≤m) (lm : m<n) i (j : Fin N),
    (H.birth m fm lm).clock i ≠ reflectedSite 1 j
  offOlder : ∀ m (fm : fixedDepthIndex L≤m) (lm : m<n) i (j : Fin (fixedDepthCopyTotal L m)),
    j.val∈fixedDepthEarlierCopyOrdinals L m →
      (H.birth m fm lm).clock i ≠ clockMap (j.castLE (fixedDepthCopyTotal_le fm lm.le))
  offFuture : ∀ m (fm : fixedDepthIndex L≤m) (lm : m<n) i (v : ℕ),
    v∈fixedDepthFutureVisits L m N → ∀ j, (H.birth m fm lm).clock i ≠ noncopy v j

/-- The exact old-loan hypotheses of the paid steady append follow
from the actual ownership ledger. Different births are separated by
the younger's earlier-ordinal exclusions and no re-entry, not by a
global clock-distinctness premise. -/
theorem FixedDepthCopyClockAudit.loanReceipts {old L n N : ℕ} {A : Matrix (Fin old) (Fin old) K}
    {H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun m => m+L+2)}
    {noncopy : ∀ m, Fin (fixedDepthNoncopySlots L m) → K}
    (T : FixedDepthCopyClockAudit H N noncopy) (big : 10≤L) (bound : n≤N)
    {cutStart : fixedDepthIndex L≤fixedDepthLoanCut L n}
    (P : H.YoungestLoans (fixedDepthLoanCut L n) (fixedDepthCopyDemand L n) (n+2) cutStart)
    (member : ∀ i, (fixedDepthCopyTotal L (P.pick i).1.val+(P.pick i).2.val)∈
      fixedDepthLoanOrdinals L n) :
    (∀ i, ∃ j : Fin (fixedDepthCopyTotal L n),
      j.val=fixedDepthCopyTotal L (P.pick i).1.val+(P.pick i).2.val ∧
        j.val∈fixedDepthLoanOrdinals L n ∧ P.actual.clock i=T.clockMap j) ∧
      Function.Injective P.actual.clock ∧
      (∀ i (j : Fin N), P.actual.clock i≠reflectedSite 1 j) ∧
      (∀ i j, noncopy n j≠P.actual.clock i) := by
  let birthWindow := Finset.Ico (fixedDepthLoanCut L n) n
  let first (m : birthWindow) := cutStart.trans (Finset.mem_Ico.mp m.property).1
  let last (m : birthWindow) := (Finset.mem_Ico.mp m.property).2
  let cohort (m : birthWindow) := H.birth m.val (first m) (last m)
  have actual (i : Fin (fixedDepthCopyDemand L n)) :
      P.actual.clock i = (cohort (P.pick i).1).clock (P.pick i).2 := (P.owned i).1
  have different {m k : birthWindow} (lt : m.val<k.val)
      (i : Fin (fixedDepthCopyMarks L m.val)) (j : Fin (fixedDepthCopyMarks L k.val))
      (live : (fixedDepthCopyTotal L m.val+i.val)∈fixedDepthLoanOrdinals L n) :
      (cohort k).clock j≠(cohort m).clock i := by
    let ordinal := fixedDepthCopyOrdinal (first m) lt i
    have paid : ordinal.val∈fixedDepthEarlierCopyOrdinals L k.val :=
      fixedDepthEarlierCopy_mem_of_later big (last k).le ordinal.isLt live
    have away := T.offOlder k.val (first k) (last k) j ordinal paid
    have same :
        ordinal.castLE (fixedDepthCopyTotal_le (first k) (last k).le) =
          fixedDepthCopyOrdinal (first m) (last m) i :=
      Fin.ext rfl
    rw [same,← T.clockAt m.val (first m) (last m) i] at away
    exact away
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    let m := (P.pick i).1
    let j := (P.pick i).2
    exact ⟨fixedDepthCopyOrdinal (first m) (last m) j,rfl,member i,
      (actual i).trans (T.clockAt m.val (first m) (last m) j)⟩
  · intro i j eq
    apply P.pick.injective
    have other : ∀ u v : PlacedHistory.Inventory (fixedDepthCopyMarks L) birthWindow,
        (fixedDepthCopyTotal L u.1.val+u.2.val)∈fixedDepthLoanOrdinals L n →
        (fixedDepthCopyTotal L v.1.val+v.2.val)∈fixedDepthLoanOrdinals L n →
        (cohort u.1).clock u.2=(cohort v.1).clock v.2 → u=v := by
      rintro ⟨m,im⟩ ⟨k,ik⟩ hm hk clocks
      by_cases same : m.val=k.val
      · have ident : m=k := Subtype.ext same
        subst k
        exact congrArg (Sigma.mk m) ((T.distinctAtBirth m.val (first m) (last m)) clocks)
      · rcases lt_or_gt_of_ne same with lt|gt
        · exact (different lt im ik hm clocks.symm).elim
        · exact (different gt ik im hk clocks).elim
    exact other (P.pick i) (P.pick j) (member i) (member j)
      ((actual i).symm.trans (eq.trans (actual j)))
  · intro i j
    rw [actual]
    exact T.offPins _ _ _ (P.pick i).2 j
  · intro i j
    rw [actual]
    exact (T.offFuture _ _ _ (P.pick i).2 n
      (fixedDepthFutureVisits_mem_of_owner (P.pick i).1.property bound) j).symm


/-- An independently selected noncopy assignment for each later
birth. No copy clock after entry is present in this pass. -/
structure FixedDepthNoncopyBook {P L extra : ℕ} (E : FixedDepthEntry K P L extra)
    (N : ℕ) (box : Finset K) where
  birth : ∀ m, fixedDepthIndex L<m → m≤N → FixedDepthNoncopyClocks E N m box

noncomputable def FixedDepthNoncopyBook.clocks {P L extra N : ℕ}
    {E : FixedDepthEntry K P L extra} {box : Finset K} (B : FixedDepthNoncopyBook E N box)
    (m : ℕ) : Fin (fixedDepthNoncopySlots L m) → K :=
  if valid : fixedDepthIndex L<m ∧ m≤N then (B.birth m valid.1 valid.2).clock else fun _ => 0

theorem FixedDepthNoncopyBook.clocks_at {P L extra N m : ℕ}
    {E : FixedDepthEntry K P L extra} {box : Finset K} (B : FixedDepthNoncopyBook E N box)
    (first : fixedDepthIndex L<m) (last : m≤N) :
    B.clocks m=(B.birth m first last).clock := by
  unfold clocks
  rw [dite_eq_left (show fixedDepthIndex L<m ∧ m≤N from ⟨first,last⟩)]

/-- Choose the whole first pass by the already checked independent
finite boxes, keeping all protected actual entry values fixed. -/
theorem FixedDepthEntry.exists_noncopyBook {P L extra N : ℕ} (E : FixedDepthEntry K P L extra)
    (big : 10≤L) (within : 2*N+1≤P) (paid : (P.factorial : K)≠0)
    (box : Finset K) (wide : 2*N+1+5*(L*L)<box.card) :
    Nonempty (FixedDepthNoncopyBook E N box) :=
  ⟨⟨fun _ first last => Classical.choice
    (E.exists_noncopyClocks_on_box big first last within paid box wide)⟩⟩

/-- The audit starts with the very same left-role clocks as the
physical entry. There are no older clocks and all later possible
noncopy neighbours were explicitly forbidden in their first pass. -/
noncomputable def FixedDepthEntry.copyClockAudit {P L extra N : ℕ}
    (E : FixedDepthEntry K P L extra) (big : 10≤L) (within : 2*N+1≤P)
    {box : Finset K} (B : FixedDepthNoncopyBook E N box) :
    FixedDepthCopyClockAudit (E.copyHistory big) N B.clocks := by
  let m₀ := fixedDepthIndex L
  have marks : fixedDepthCopyMarks L m₀=2*L+3 := fixedDepthCopyMarks_entry big
  have total : fixedDepthCopyTotal L (m₀+1)=2*L+3 := by
    unfold fixedDepthCopyTotal PlacedHistory.loanOffset
    change ∑ m ∈ Finset.Ico m₀ (m₀+1), fixedDepthCopyMarks L m = _
    rw [Nat.Ico_succ_singleton,Finset.sum_singleton,marks]
  have pinCap : N≤P/2 := by omega
  let clockMap (i : Fin (fixedDepthCopyTotal L (m₀+1))) :=
    E.cohort.clock (Sum.inl (i.cast total))
  refine ⟨clockMap,?_,?_,?_,?_,?_⟩
  · intro m fm lm i
    have only : m=m₀ := by omega
    subst m
    change E.cohort.clock (Sum.inl (i.cast marks)) =
      E.cohort.clock (Sum.inl ((fixedDepthCopyOrdinal fm lm i).cast total))
    apply congrArg (fun j => E.cohort.clock (Sum.inl j))
    apply Fin.ext
    simp [fixedDepthCopyOrdinal,fixedDepthCopyTotal,PlacedHistory.loanOffset,m₀]
    rfl
  · intro m fm lm i j eq
    have only : m=m₀ := by omega
    subst m
    exact Fin.cast_injective marks (Sum.inl.inj (E.distinct eq))
  · intro m fm lm i j
    have only : m=m₀ := by omega
    subst m
    exact E.offPins (Sum.inl (i.cast marks)) (j.castLE pinCap)
  · intro m fm lm i j _
    have only : m=m₀ := by omega
    subst m
    have impossible := j.isLt
    simp [fixedDepthCopyTotal,PlacedHistory.loanOffset,m₀] at impossible
  · intro m fm lm i v mem j
    have only : m=m₀ := by omega
    subst m
    have first : m₀<v := (Finset.mem_Ico.mp (Finset.mem_filter.mp mem).1).1
    have last : v≤N := (Finset.mem_filter.mp mem).2.2
    rw [B.clocks_at first last]
    exact ((B.birth v first last).offEntry j (i.cast marks)).symm


/-- Append only the newly chosen copy clocks to the ordinal ledger.
Every prior ordinal still names its former clock, even though its
owning physical stage now sits in a larger closed tableau. -/
def FixedDepthCopyClockAudit.onAppend {old L n N : ℕ} {A : Matrix (Fin old) (Fin old) K}
    {H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun m => m+L+2)}
    {noncopy : ∀ m, Fin (fixedDepthNoncopySlots L m) → K}
    (T : FixedDepthCopyClockAudit H N noncopy) (start : fixedDepthIndex L≤n)
    {box : Finset K} (choice : FixedDepthCopyClocks L n N box T.clockMap noncopy)
    {x : Fin (fixedDepthNoncopySlots L n) → K}
    (S : FixedDepthSteadyAppend H choice.clock x) :
    FixedDepthCopyClockAudit S.copyHistory N noncopy := by
  have count : fixedDepthCopyTotal L (n+1)=fixedDepthCopyTotal L n+fixedDepthCopyMarks L n :=
    Finset.sum_Ico_succ_top start (fixedDepthCopyMarks L)
  let embed (j : Fin (fixedDepthCopyTotal L n)) : Fin (fixedDepthCopyTotal L (n+1)) :=
    j.castLE (fixedDepthCopyTotal_le start (Nat.le_succ n))
  let clocks (j : Fin (fixedDepthCopyTotal L (n+1))) : K :=
    Fin.addCases (motive := fun _ => K) T.clockMap choice.clock (j.cast count)
  have oldValue (j : Fin (fixedDepthCopyTotal L n)) : clocks (embed j)=T.clockMap j := by
    change Fin.addCases (motive := fun _ => K) T.clockMap choice.clock ((embed j).cast count) = _
    rw [show (embed j).cast count=j.castAdd (fixedDepthCopyMarks L n) from Fin.ext rfl,
      Fin.addCases_left]
  have newValue (i : Fin (fixedDepthCopyMarks L n)) :
      clocks (fixedDepthCopyOrdinal start (Nat.lt_succ_self n) i)=choice.clock i := by
    unfold clocks
    rw [show (fixedDepthCopyOrdinal start (Nat.lt_succ_self n) i).cast count =
      i.natAdd (fixedDepthCopyTotal L n) from Fin.ext rfl,Fin.addCases_right]
  have oldRows (m : ℕ) (fm : fixedDepthIndex L≤m) (lm : m<n) :
      (S.copyHistory.birth m fm (lm.trans (Nat.lt_succ_self n))).clock=(H.birth m fm lm).clock := by
    dsimp only [FixedDepthSteadyAppend.copyHistory]
    rw [PlacedHistory.append_birth_of_lt _ _ _ _ fm lm]
    rfl
  have newRows : (S.copyHistory.birth n start (Nat.lt_succ_self n)).clock=choice.clock := by
    dsimp only [FixedDepthSteadyAppend.copyHistory]
    rw [PlacedHistory.append_birth_last _ _ _ _ start]
  refine ⟨clocks,?_,?_,?_,?_,?_⟩
  · intro m fm lm i
    by_cases earlier : m<n
    · rw [oldRows m fm earlier, T.clockAt m fm earlier]
      exact (oldValue (fixedDepthCopyOrdinal fm earlier i)).symm
    · have same : m=n := by omega
      subst m
      exact (congrFun newRows i).trans (newValue i).symm
  · intro m fm lm
    by_cases earlier : m<n
    · rw [oldRows m fm earlier]
      exact T.distinctAtBirth m fm earlier
    · have same : m=n := by omega
      subst m
      rw [newRows]
      exact choice.distinct
  · intro m fm lm i j
    by_cases earlier : m<n
    · rw [oldRows m fm earlier]
      exact T.offPins m fm earlier i j
    · have same : m=n := by omega
      subst m
      rw [newRows]
      exact choice.offPins i j
  · intro m fm lm i j mem
    by_cases earlier : m<n
    · rw [oldRows m fm earlier]
      have rank :
          j.castLE (fixedDepthCopyTotal_le fm lm.le) =
            embed (j.castLE (fixedDepthCopyTotal_le fm earlier.le)) := Fin.ext rfl
      rw [rank, oldValue]
      exact T.offOlder m fm earlier i j mem
    · have same : m=n := by omega
      subst m
      rw [newRows]
      change choice.clock i≠clocks (embed j)
      rw [oldValue]
      exact choice.offEarlier i j mem
  · intro m fm lm i v mem j
    by_cases earlier : m<n
    · rw [oldRows m fm earlier]
      exact T.offFuture m fm earlier i v mem j
    · have same : m=n := by omega
      subst m
      rw [newRows]
      exact choice.offFuture i v mem j

set_option maxHeartbeats 1500000 in
/-- One actual inductive fixed-depth lift, including old loans when
the suffix is nonempty. Its chronological clock audits provide all
the old-loan hypotheses; no additional rank or separation is assumed. -/
theorem FixedDepthCopyClockAudit.exists_paidSucc {P L N n old extra h : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    {H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun m => m+L+2)}
    {E : FixedDepthEntry K P L extra} {box : Finset K} (B : FixedDepthNoncopyBook E N box)
    (T : FixedDepthCopyClockAudit H N B.clocks)
    (big : 10≤L) (started : fixedDepthIndex L<n) (bound : n≤N) (run : fixedDepthFirstLoan L≤N)
    (within : 2*N+1≤P) (paid : (P.factorial : K)≠0) (wide : 2*N+1+5*(L*L)<box.card)
    (lower : A.IsLowerTriangular) (diagonal : ∀ i, A i i=1) (hold : HasOrder (2*n-1) A b)
    (prior : PlacedCohort A (Fin h) (n+L+1)) (priorDistinct : Function.Injective prior.clock)
    (priorBanks : NextCohortBanks prior.clock (n-1) L) :
    ∃ (choice : FixedDepthCopyClocks L n N box T.clockMap B.clocks)
      (S : FixedDepthSteadyAppend H choice.clock (B.birth n started bound).clock),
      Nonempty (FixedDepthCopyClockAudit S.copyHistory N B.clocks) := by
  obtain ⟨choice⟩ :=
    exists_fixedDepthCopyClocks_on_box big started.le bound run paid box wide T.clockMap B.clocks
  obtain ⟨_,loan,member⟩ := H.exists_fixedDepth_loans big started.le
  obtain ⟨own,distinct,offPins,offNoncopy⟩ := T.loanReceipts big bound loan member
  let current := B.birth n started bound
  have regard : B.clocks n=current.clock := B.clocks_at started bound
  have sep (i : Fin (fixedDepthCopyDemand L n)) (j : Fin (fixedDepthNoncopySlots L n)) :
      current.clock j≠loan.actual.clock i := regard ▸ offNoncopy i j
  obtain ⟨S⟩ := H.exists_paid_fixedDepthSteadyAppend big started bound within paid lower diagonal
    hold prior priorDistinct priorBanks wide choice current regard loan own distinct offPins sep
  exact ⟨choice,S,⟨T.onAppend started.le choice S⟩⟩

end RKResearch.Certified.SDIRKReusableCohorts
