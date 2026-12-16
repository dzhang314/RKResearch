module

public import RKCert.ReviewedNative.SDIRKPlacedHistory
public import RKCert.ReviewedNative.SDIRKMarkedBirth
public import Mathlib.Data.Nat.Sqrt
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The actual marked state at the start of the moving-depth schedule -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open FiniteRootedTree NewtonTail ParametricNodalMoments
open scoped Matrix

/-- The initial ramp starts at depth zero and catches the square-root schedule. -/
def movingDepth (m : ℕ) : ℕ := min (m-99) (Nat.sqrt (m/2))

def movingMarks (m : ℕ) : ℕ := if m=99 then 99 else 2*movingDepth m+6

def movingGrade (m : ℕ) : ℕ := m+movingDepth m+2

theorem movingDepth_on_ramp {m : ℕ} (cap : m≤106) : movingDepth m = m-99 := by
  unfold movingDepth
  apply min_eq_left
  have small : m-99≤7 := by omega
  by_cases lo : m<99
  · simp [show m-99=0 by omega]
  · have seven : 7≤Nat.sqrt (m/2) := Nat.le_sqrt.mpr (by omega)
    exact small.trans seven

/-- The previous birth pays both next-step banks at its own clocks,
independently of whether the next lift is steady or increases depth. -/
structure NextCohortBanks {K : Type*} [Field K] {h : ℕ} (x : Fin h → K) (m L : ℕ) : Prop where
  base : ∃ S : Finset (Fin h), S.card=2 ∧ MvPolynomial.eval x (sampleGramGate S (m-1)) ≠ 0
  deep : ∃ S : Finset (Fin h), S.card=2*(L+1) ∧
    MvPolynomial.eval x (sampleGramGate S (m-L-1)) ≠ 0

/-- The order budget and actual persistent physical cohorts after birth m.
Distinctness across births is only required if the earlier cohort was
still live when the later was born. Expired clock values may recur. -/
structure MovingState (K : Type*) [Field K] (P m width : ℕ) where
  A : Matrix (Fin width) (Fin width) K
  b : Fin width → K
  lower : A.IsLowerTriangular
  diagonal : ∀ i, A i i=1
  order : HasOrder (2*m+1) A b
  first : 99≤m
  placed : PlacedHistory A 99 (m+1) movingMarks movingGrade
  distinct : ∀ n (f : 99≤n) (l : n<m+1), Function.Injective (placed.birth n f l).clock
  separated : ∀ u v (fu : 99≤u) (lu : u<m+1) (fv : 99≤v) (lv : v<m+1),
    u<v → v≤u+movingDepth u → ∀ i j, (placed.birth u fu lu).clock i ≠ (placed.birth v fv lv).clock j
  pins : ∀ n (f : 99≤n) (l : n<m+1) i (j : Fin (P/2)),
    (placed.birth n f l).clock i ≠ reflectedSite 1 j
  nextBanks : NextCohortBanks (placed.birth m first (Nat.lt_succ_self m)).clock m (movingDepth m)

/-- The same fully paid order-199 construction enters the inductive
state with literal chronological positions and both (identical) next
banks at depth zero. -/
theorem exists_paidMovingState99_on_box_three {K : Type*} [Field K]
    (P : ℕ) (scope : 199≤P) (box : Finset K) (wide : 3*P<box.card) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P 99 10001) := by
  obtain ⟨A,b,y,C,lower,diag,ord,inj,pins,gate,_⟩ := exists_paidMarked199_on_box_three P scope box wide paid
  let born : PlacedCohort A (Fin (movingMarks 99)) (movingGrade 99) := ⟨y,C⟩
  let placed : PlacedHistory A 99 100 movingMarks movingGrade := PlacedHistory.singleton born
  refine ⟨⟨A,b,lower,diag,ord,le_rfl,placed,?_,?_,?_,?_⟩⟩
  · intro m f l
    have eq : m=99 := by omega
    subst m
    exact inj
  · intro u v fu lu fv lv lt _
    omega
  · intro m f l
    have eq : m=99 := by omega
    subst m
    exact pins
  · let pair : Finset (Fin 99) := {0,1}
    exact ⟨⟨pair,by decide,gate⟩,⟨pair,by decide,gate⟩⟩

/-- The previous box interface keeps its original size guard. -/
theorem exists_paidMovingState99_on_box {K : Type*} [Field K]
    (P : ℕ) (scope : 199≤P) (box : Finset K) (wide : 5*P<box.card) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P 99 10001) :=
  exists_paidMovingState99_on_box_three P scope box (by omega) paid

/-- The original finite-field state uses all elements as its search box. -/
theorem exists_paidMovingState99 {K : Type*} [Field K] [Fintype K]
    (P : ℕ) (scope : 199≤P) (wide : 5*P<Fintype.card K) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P 99 10001) :=
  exists_paidMovingState99_on_box P scope Finset.univ (by simpa only [Finset.card_univ] using wide) paid

end RKResearch.Certified.SDIRKReusableCohorts
