module

public import RKCert.ReviewedNative.SDIRKMovingState
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The loan inventory on the actual moving-depth clock schedule -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail
open scoped Matrix BigOperators

theorem movingDepth_mono : Monotone movingDepth := by
  intro n m h
  exact min_le_min (Nat.sub_le_sub_right h _) (Nat.sqrt_le_sqrt (Nat.div_le_div_right h))

theorem movingDepth_succ_le (m : ℕ) : movingDepth (m+1) ≤ movingDepth m+1 := by
  have lo : m+1-99 ≤ m-99+1 := by omega
  have hi : Nat.sqrt ((m+1)/2) ≤ Nat.sqrt (m/2)+1 :=
    (Nat.sqrt_le_sqrt (by omega : (m+1)/2 ≤ m/2+1)).trans (Nat.sqrt_succ_le_succ_sqrt _)
  unfold movingDepth
  by_cases h : m-99 ≤ Nat.sqrt (m/2)
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans lo
  · rw [min_eq_right (by omega : Nat.sqrt (m/2) ≤ m-99)]
    exact (min_le_right _ _).trans hi

theorem movingDepth_sq (n : ℕ) : 2*(movingDepth n*movingDepth n)≤n := by
  have square := Nat.le_sqrt.mp (min_le_right (n-99) (Nat.sqrt (n/2)))
  change movingDepth n*movingDepth n ≤ n/2 at square
  omega

theorem movingDepth_linearBudget {n : ℕ} (head : 100≤n) : 14*movingDepth n≤n := by
  have sq := movingDepth_sq n
  by_cases seven : 7≤movingDepth n
  · have large := Nat.mul_le_mul_right (movingDepth n) seven
    omega
  · omega

theorem movingDepth_eq_sqrt {n : ℕ} (head : 106≤n) : movingDepth n = Nat.sqrt (n/2) := by
  have mul : 8*(n-99+1)≤(n-99+1)*(n-99+1) := Nat.mul_le_mul_right _ (by omega)
  have bound : n/2 < (n-99+1)*(n-99+1) := (show n/2 < 8*(n-99+1) by omega).trans_le mul
  exact min_eq_right (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr bound))

/-- Overlap of a birth with the next intake only occurs in the last
depth-many births, regardless of the ages actually selected for loans. -/
theorem moving_live_mark_budget {n : ℕ} (started : 99<n) :
    (∑ u ∈ eligibleCohorts movingDepth 99 n, movingMarks u) ≤ n+6*movingDepth n := by
  let d := movingDepth n
  let live := eligibleCohorts movingDepth 99 n
  have window : live ⊆ Finset.Ico (n-d) n := by
    intro u hu
    obtain ⟨_,earlier,alive⟩ := mem_eligibleCohorts.mp hu
    have small : movingDepth u≤d := movingDepth_mono earlier.le
    exact Finset.mem_Ico.mpr ⟨by omega,earlier⟩
  have size : ∀ u∈live, movingMarks u≤2*d+6 := by
    intro u hu
    obtain ⟨_,earlier,alive⟩ := mem_eligibleCohorts.mp hu
    have small : movingDepth u≤d := movingDepth_mono earlier.le
    have notSeed : u≠99 := by
      intro seed
      subst u
      change n≤99+0 at alive
      omega
    rw [movingMarks,ite_eq_right notSeed]
    omega
  have depthCap : d≤n := by exact (min_le_left _ _).trans (Nat.sub_le _ _)
  calc
    _ ≤ ∑ _u∈live, (2*d+6) := Finset.sum_le_sum size
    _ ≤ ∑ _u∈Finset.Ico (n-d) n, (2*d+6) :=
      Finset.sum_le_sum_of_subset_of_nonneg window (fun _ _ _ => Nat.zero_le _)
    _ = d*(2*d+6) := by
      rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.card_Ico, Nat.sub_sub_self depthCap]
    _ ≤ n+6*d := by
      have sq : 2*(d*d)≤n := movingDepth_sq n
      rw [Nat.mul_add,Nat.mul_left_comm d 2,Nat.mul_comm d 6]
      omega

/-- The actual recent physical cohorts pay the whole copy demand
after warmup. The three extra free positions of the paid rule need
not be borrowed. -/
theorem moving_recent_copy_capacity {n : ℕ} (ready : 113≤n) (prep : ℕ) :
    n-(movingMarks n+prep) ≤ ∑ u ∈ eligibleCohorts movingDepth 99 n, movingMarks u := by
  let d := movingDepth n
  let w := d-1
  have seven : 7≤d := calc
    7 = movingDepth 106 := by rw [movingDepth_on_ramp le_rfl]
    _ ≤ d := movingDepth_mono (by omega)
  have deq : d=w+1 := by dsimp [w]; omega
  have sq : 2*(d*d)≤n := movingDepth_sq n
  have smallSquare : 2*(w*w)+w≤n := by
    refine (show 2*(w*w)+w≤2*(d*d) by
      rw [deq]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega).trans sq
  have pastHead : 99+2*w≤n := by
    by_cases small : d≤8
    · omega
    · have large : 9*d≤d*d := Nat.mul_le_mul_right d (by omega)
      omega
  have durable (u : ℕ) (here : u∈Finset.Ico (n-w) n) : w≤movingDepth u := by
    have first := (Finset.mem_Ico.mp here).1
    have paid : w≤Nat.sqrt (u/2) := Nat.le_sqrt.mpr (by omega)
    exact le_min (by omega) paid
  have count (u : ℕ) (here : u∈Finset.Ico (n-w) n) : 2*w+6≤movingMarks u := by
    have first := (Finset.mem_Ico.mp here).1
    have du := durable u here
    by_cases seed : u=99
    · omega
    · rw [movingMarks,ite_eq_right seed]
      omega
  have payment (u : ℕ) (hu : u∈Finset.Ico (n-w) n) :
      2*w+6≤(Finset.range (movingMarks u)).card := by
    rw [Finset.card_range]
    exact count u hu
  have paid : w*(2*w+6) ≤ ∑ u ∈ eligibleCohorts movingDepth 99 n, movingMarks u := by
    simpa only [Finset.card_range] using
      recent_eligible_capacity (fun u => Finset.range (movingMarks u)) (life:=movingDepth)
        (start:=99) (n:=n) (window:=w) (supply:=2*w+6) (by omega) durable payment
  have upper : n < 2*((d+1)*(d+1)) := by
    have hi := Nat.lt_succ_sqrt (n/2)
    rw [← movingDepth_eq_sqrt (by omega)] at hi
    change n/2 < (d+1)*(d+1) at hi
    omega
  have exactCount : w*(2*w+6)+(2*d+6) = 2*((d+1)*(d+1)) := by
    rw [deq]
    ring
  apply le_trans _ paid
  apply Nat.sub_le_iff_le_add.mpr
  rw [movingMarks,ite_eq_right (show n≠99 by omega), ← Nat.add_assoc]
  change n≤w*(2*w+6)+(2*d+6)+prep
  omega

/-- Early no-copy steps use the same zero-demand interface. Later
steps schedule only actual labels of a protected active birth. -/
def movingCopyDemand (n prep : ℕ) : ℕ :=
  if n<113 then 0 else n-(movingMarks n+prep)

abbrev MovingLiveLabels (n : ℕ) :=
  PlacedHistory.Inventory movingMarks (eligibleCohorts movingDepth 99 n)

namespace MovingState

variable {K : Type*} [Field K] {P m old : ℕ}

private theorem valid_live {u n : ℕ} (here : u∈eligibleCohorts movingDepth 99 n) :
    99≤u ∧ u<n := ⟨(mem_eligibleCohorts.mp here).1,(mem_eligibleCohorts.mp here).2.1⟩

/-- Every loan is drawn from a real old physical row paid through
size n+2, regardless of its birth's higher local grade. -/
def liveCohort (S : MovingState K P m old) :
    PlacedCohort S.A (MovingLiveLabels (m+1)) (m+1+2) :=
  S.placed.inventory (eligibleCohorts movingDepth 99 (m+1)) (fun _ hu =>
    ⟨(mem_eligibleCohorts.mp hu).1,(mem_eligibleCohorts.mp hu).2.1⟩) (fun _ hu =>
    Nat.add_le_add_right (mem_eligibleCohorts.mp hu).2.2 2)

theorem liveCohort_injective (S : MovingState K P m old) :
    Function.Injective S.liveCohort.clock := by
  rintro ⟨u,i⟩ ⟨v,j⟩ same
  have lu := valid_live u.property
  have lv := valid_live v.property
  have agree : (S.placed.birth u lu.1 lu.2).clock i = (S.placed.birth v lv.1 lv.2).clock j := same
  by_cases equal : (u : ℕ)=v
  · have e : u=v := Subtype.ext equal
    subst v
    exact congrArg (Sigma.mk u) ((S.distinct u lu.1 lu.2) agree)
  · exfalso
    rcases lt_or_gt_of_ne equal with h | h
    · exact S.separated u v lu.1 lu.2 lv.1 lv.2 h
        (lv.2.le.trans (mem_eligibleCohorts.mp u.property).2.2) i j agree
    · exact S.separated v u lv.1 lv.2 lu.1 lu.2 h
        (lu.2.le.trans (mem_eligibleCohorts.mp v.property).2.2) j i agree.symm

theorem liveCohort_avoids_pin (S : MovingState K P m old)
    (i : MovingLiveLabels (m+1)) (j : Fin (P/2)) :
    S.liveCohort.clock i ≠ reflectedSite 1 j :=
  S.pins _ (valid_live i.1.property).1 (valid_live i.1.property).2 i.2 j

/-- Select a complete moving loan plan with no assumed placement or
clock distinctness beyond the proved physical history invariant. -/
theorem exists_copy_selection (S : MovingState K P m old) (prep : ℕ) :
    ∃ e : Fin (movingCopyDemand (m+1) prep) ↪ MovingLiveLabels (m+1),
      Function.Injective (S.liveCohort.clock ∘ e) := by
  have req : movingCopyDemand (m+1) prep ≤
      ∑ u ∈ eligibleCohorts movingDepth 99 (m+1), movingMarks u := by
    unfold movingCopyDemand
    split
    · exact Nat.zero_le _
    · exact moving_recent_copy_capacity (by omega) prep
  obtain ⟨e⟩ := PlacedHistory.exists_selection movingMarks _ _ req
  exact ⟨e,S.liveCohort_injective.comp e.injective⟩

end MovingState
end RKResearch.Certified.SDIRKReusableCohorts
