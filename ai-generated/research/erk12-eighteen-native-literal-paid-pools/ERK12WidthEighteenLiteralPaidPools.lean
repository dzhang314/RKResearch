module
public import ERK12WidthEighteenProtectedClosed
public import ERK12WidthEighteenRawHKernel
public import ERK12ProtectedClockPools
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def sharpSuccessorSlots : Finset (Fin 18) := Finset.univ.filter (fun i => (13:ℕ)≤(i:ℕ))

theorem sharpSuccessorSlots_card : sharpSuccessorSlots.card=5 := by decide

/-- Clock factors are the true reflected h factors at each original
coordinate. The placement of the scalar factors is immaterial. -/
theorem sharp_h_mark_eq_clockMoment (v : Fin 18→K) (k : ℕ) :
    row (reflectedHMark A b k) v=
      clockMoment (quadraticSeed A b) (reflectedClock A) v k := by
  simp only [clockMoment,row_apply,dotProduct,reflectedHMark_at]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [CharZero K]

/-- The two signed local pools of every genuine late pure advance
are separately zero on the original sharp order-twelve tableau.
LateAt 12 means the input starts at physical row thirteen; five
actual successor slots remain. No living-spill, clock separation,
or quotient order premise is needed to kill the pools. -/
theorem actual_sharp_literal_paid_successor_pools
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v : Fin 18→K} (pure : v∈zeroSpace A 6) (late : LateAt 12 v) :
    mat A v∈zeroSpace A 7 ∧
      (∀ z,clockCharge b (reflectedClock A) (mat A v) z=0) ∧
      (∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) (mat A v) z=0) := by
  have finalRows := actual_sharp_protected_successors_native ha ho f6
  obtain ⟨through,_,hMp⟩ := actual_sharp_paid_successor_probes ha ho f6 pure
  have hLate := late.mat ha
  have sup (i : Fin 18) (outside : i∉sharpSuccessorSlots) : mat A v i=0 := by
    apply hLate
    by_contra! after
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,after⟩)
  have nodesDistinct : reflectedClock A penultimate18≠reflectedClock A (Fin.last 17) := by
    intro same
    apply finalRows.penOffUnit
    change (1:K)-nodes A penultimate18=1-nodes A (Fin.last 17) at same
    rw [finalRows.lastUnit,sub_self] at same
    exact (sub_eq_zero.mp same).symm
  have bMom (k : ℕ) (lim : k<5) : clockMoment b (reflectedClock A) (mat A v) k=0 := by
    rw [native_clockMoment ho (zeroSpace_le_treeSpace A 7 through) (by omega)]
    have m := tap_zeroSpace ho (m:=k) (j:=7) (by omega) through
    change tap A b k (mat A v)=0 at m
    rw [m,mul_zero]
  have hMom (k : ℕ) (lim : k<3) : clockMoment (quadraticSeed A b)
      (reflectedClock A) (mat A v) k=0 := by
    rw [←sharp_h_mark_eq_clockMoment]
    exact hMp ⟨k,lim⟩
  refine ⟨through,protected_paid_pools_zero b (quadraticSeed A b) (reflectedClock A)
    (mat A v) sharpSuccessorSlots sharpSuccessorSlots_card.le sup
    (p:=penultimate18) (q:=Fin.last 17) (by decide) (by decide)
    finalRows.penLive finalRows.lastLive nodesDistinct bMom hMom⟩

#print axioms sharpSuccessorSlots_card
#print axioms sharp_h_mark_eq_clockMoment
#print axioms actual_sharp_literal_paid_successor_pools

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
