module
public import ERK12WidthEighteenAllRawFold
public import ERK12WidthEighteenSaturatedRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]

theorem clockCharge_single_clock {s : ℕ} {b y v : Fin s → K} {a : K}
    (only : ∀ i,v i≠0 → y i=a) (z : K) :
    clockCharge b y v z=(if z=a then row b v else 0) := by
  classical
  by_cases same : z=a
  · subst z
    rw [ite_eq_left rfl]
    simp only [clockCharge,row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    by_cases nz : v i=0
    · simp [clockPart,nz]
    · simp only [clockPart,ite_eq_left (only i nz)]
  · rw [ite_eq_right same]
    simp only [clockCharge,row_apply,dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases nz : v i=0
    · simp [clockPart,nz]
    · have off : y i≠z := fun eq=>same (eq.symm.trans (only i nz))
      simp only [clockPart,ite_eq_right off,mul_zero]

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A one-clock original numerical column with its zeroth mass zero
has zero true scalar model when it is anchored at the original origin. -/
theorem actual_sharp_anchored_single_clock_pure
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {v : Fin 18 → K} (grade : v∈treeSpace A 6) (origin : v 0=0)
    {a : K} (only : ∀ i,v i≠0 → reflectedClock A i=a) (mass : row b v=0) :
    v∈zeroSpace A 6 := by
  apply origin_paid_probes_pure strict ho (q:=6) (by decide) (by decide) grade origin
  intro q _
  have rewrite : probe A b q v=(1-a)^q*row b v := by
    simp only [probe,row_apply,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases nz : v i=0
    · simp only [nz,mul_zero]
    · have read := only i nz
      change (1:K)-nodes A i=a at read
      have ordinary : nodes A i=1-a := by linear_combination -read
      rw [ordinary]
      ring
  rw [rewrite,mass,mul_zero]

theorem sharp_retained_exterior_late (Q : SharpPaidRetraction A b)
    {cut : Fin 18} {v : Fin 18 → K}
    (sup : ∀ i∉sharpRetainedExterior Q cut,v i=0) : LateAt cut.val v := by
  intro i before
  exact sup i (fun here=>Nat.not_lt_of_ge
    (mem_retainedAtOrAfter.mp (Finset.mem_erase.mp here).2).2 before)

variable [CharZero K]

/-- A visible actual unit-clock exterior read produces a true late
pure spill by terminal compensation. Unlike the no-spill proof
this retains, rather than suppresses, the new pure terminal read. -/
theorem actual_sharp_unit_exterior_spill
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (atCut : SharpRetainedCut Q.kept cut)
    {v : Fin 18 → K} (grade : v∈treeSpace A 6)
    (sup : ∀ i∉sharpRetainedExterior Q cut,v i=0)
    (endOnly : ∀ i,v i≠0 → reflectedClock A i=0) (vis : row b v≠0) :
    ActualSharpLateSpill A b cut := by
  classical
  let t := Fin.last 17
  let α := row b v/b t
  let w := v-α•coordinate (K:=K) t
  have prot := actual_sharp_protected_successors_native strict ho f6
  have vt : v t=0 := sup t (fun e=>(Finset.mem_erase.mp e).1 rfl)
  have lateV := sharp_retained_exterior_late Q sup
  have v0 : v 0=0 := lateV 0 (Nat.pos_of_ne_zero (fun z=>atCut.nonOrigin (Fin.ext z)))
  have unit (i) (nz : v i≠0) : nodes A i=1 := by
    have value := endOnly i nz
    change (1:K)-nodes A i=0 at value
    exact (sub_eq_zero.mp value).symm
  have pure : w∈zeroSpace A 6 :=
    actual_sharp_compensate_unit_peer strict ho f6 grade v0 unit
  have lateW : LateAt cut.val w := by
    intro i hi
    have it : i≠t := fun q=>Nat.not_lt_of_ge (Fin.le_last cut) ((congrArg Fin.val q) ▸ hi)
    simp [w,coordinate,it,lateV i hi]
  have tY : reflectedClock A t=0 := by
    change (1:K)-nodes A (Fin.last 17)=0
    rw [prot.lastUnit,sub_self]
  have only (i) (nz : w i≠0) : reflectedClock A i=0 := by
    by_cases it : i=t
    · rwa [it]
    · by_contra no
      have vv : v i=0 := by
        by_contra nq
        exact no (endOnly i nq)
      exact nz (by simp [w,coordinate,it,vv])
  have terminal : w t≠0 := by
    change (v-α • coordinate (K:=K) t) t≠0
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coordinate,Pi.single_eq_same,mul_one,
      vt,zero_sub,neg_ne_zero] using (div_ne_zero vis prot.lastLive)
  have live : w∉ghostSpace b := fun none=>
    (mul_ne_zero prot.lastLive terminal) (mem_ghostSpace.mp none t)
  have mass : row b w=0 := by
    have pay := probe_zeroSpace (k:=0) ho (by decide) pure
    change probe A b 0 w=0 at pay
    simpa only [probe,pow_zero,mul_one] using pay
  refine ⟨w,pure,lateW,live,fun z=>?_⟩
  rw [clockCharge_single_clock only,mass,ite_self]

#print axioms clockCharge_single_clock
#print axioms actual_sharp_anchored_single_clock_pure
#print axioms actual_sharp_unit_exterior_spill

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
