module

public import NativeLift

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards Finset Polynomial ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 110000
set_option maxHeartbeats 0

def atStage (j : Nat) : Fin 17 := ⟨j % 17,Nat.mod_lt _ (by decide)⟩
private theorem stage_self (j : Fin 17) : atStage j.val=j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

def activeAt (j : Nat) : Nat := if j=0 then 0 else if j<8 then j+5 else j+6
noncomputable def poolNat (f : Nat→ℝ) (j : Nat) : ℝ :=
  if j=7 then (f 12+f 13)/2 else f (activeAt j)
noncomputable def pool (f : Fin 17→ℝ) (j : Nat) : ℝ := poolNat (fun j=>f (atStage j)) j

private theorem sum8_open (f : Nat→ℝ) : (∑ i∈range 8,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7 := by
  rw [sum_range_succ f 7,
    sum_range_succ f 6,
    sum_range_succ f 5,
    sum_range_succ f 4,
    sum_range_succ f 3,
    sum_range_succ f 2,
    sum_range_succ f 1,
    sum_range_succ f 0,sum_range_zero]

private theorem sum9_open (f : Nat→ℝ) : (∑ i∈range 9,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8 := by
  rw [sum_range_succ f 8,
    sum_range_succ f 7,
    sum_range_succ f 6,
    sum_range_succ f 5,
    sum_range_succ f 4,
    sum_range_succ f 3,
    sum_range_succ f 2,
    sum_range_succ f 1,
    sum_range_succ f 0,sum_range_zero]

private theorem sum14_open (f : Nat→ℝ) : (∑ i∈range 14,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13 := by
  rw [sum_range_succ f 13,
    sum_range_succ f 12,
    sum_range_succ f 11,
    sum_range_succ f 10,
    sum_range_succ f 9,
    sum_range_succ f 8,
    sum_range_succ f 7,
    sum_range_succ f 6,
    sum_range_succ f 5,
    sum_range_succ f 4,
    sum_range_succ f 3,
    sum_range_succ f 2,
    sum_range_succ f 1,
    sum_range_succ f 0,sum_range_zero]

private theorem sum15_open (f : Nat→ℝ) : (∑ i∈range 15,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14 := by
  rw [sum_range_succ f 14,
    sum_range_succ f 13,
    sum_range_succ f 12,
    sum_range_succ f 11,
    sum_range_succ f 10,
    sum_range_succ f 9,
    sum_range_succ f 8,
    sum_range_succ f 7,
    sum_range_succ f 6,
    sum_range_succ f 5,
    sum_range_succ f 4,
    sum_range_succ f 3,
    sum_range_succ f 2,
    sum_range_succ f 1,
    sum_range_succ f 0,sum_range_zero]

private theorem sum17_open (f : Nat→ℝ) : (∑ i∈range 17,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16 := by
  rw [sum_range_succ f 16,
    sum_range_succ f 15,
    sum_range_succ f 14,
    sum_range_succ f 13,
    sum_range_succ f 12,
    sum_range_succ f 11,
    sum_range_succ f 10,
    sum_range_succ f 9,
    sum_range_succ f 8,
    sum_range_succ f 7,
    sum_range_succ f 6,
    sum_range_succ f 5,
    sum_range_succ f 4,
    sum_range_succ f 3,
    sum_range_succ f 2,
    sum_range_succ f 1,
    sum_range_succ f 0,sum_range_zero]


/-- The explicit physical lift regroups by literal scalar sites. At the
doubled node this averages the actual two function values, so the
lemma also applies to a true opposite leakage pair. -/
theorem lift_regroup (r : Fin 2) (g f : Nat→ℝ) :
    (∑ j∈range (14+r.val),liftReal g j*f j)=
      ∑ k∈range (8+r.val),g k*poolNat f k := by
  have e : r.val=0∨r.val=1 := by omega
  rcases e with h|h
  · rw [h]
    change (∑ j∈range 14,liftReal g j*f j)=∑ k∈range 8,g k*poolNat f k
    rw [sum14_open,sum8_open]
    norm_num [liftReal,poolNat,activeAt]
    ring
  · rw [h]
    change (∑ j∈range 15,liftReal g j*f j)=∑ k∈range 9,g k*poolNat f k
    rw [sum15_open,sum9_open]
    norm_num [liftReal,poolNat,activeAt]
    ring

theorem cutDot (f g : Fin 17→ℝ) (n : Nat) (hn : n≤17)
    (h : ∀ j : Fin 17, n≤j.val → f j=0) :
    f ⬝ᵥ g=∑ j∈range n,f (atStage j)*g (atStage j) := by
  let fg (j : Nat) := f (atStage j)*g (atStage j)
  have he : f ⬝ᵥ g=∑ j∈range 17,fg j := by
    rw [←Fin.sum_univ_eq_sum_range fg 17]
    simp [dotProduct,fg,stage_self]
  rw [he]
  symm
  apply Finset.sum_subset (range_mono hn)
  intro j hj hnot
  have hj' := mem_range.mp hj
  have h0 : n≤j := Nat.le_of_not_gt (by simpa [mem_range] using hnot)
  change f (atStage j)*g (atStage j)=0
  rw [h (atStage j) (by simpa [atStage,Nat.mod_eq_of_lt hj'] using h0),zero_mul]

theorem nativeCompactRead (r : Fin 2) (f : Fin 17→ℝ) :
    cloneOld r ⬝ᵥ f=∑ k : Fin (nOld r),lag univ (site r) (xFresh r) k*pool f k.val := by
  let n:=14+r.val
  have hn : n≤17 := by dsimp [n]; omega
  have zeroLate (j : Fin 17) (hj : n≤j.val) : cloneOld r j=0 := by
    unfold cloneOld
    exact if_neg (Nat.not_lt.mpr hj)
  rw [cutDot _ _ n hn zeroLate]
  have hL :
      (∑ j∈range n,cloneOld r (atStage j)*f (atStage j))=
        ∑ j∈range n,liftReal (lagNat r) j*f (atStage j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h : j<n := mem_range.mp hj
    have h17 : j<17 := Nat.lt_of_lt_of_le h hn
    have h0 : j<14+r.val := h
    simp only [cloneOld,cloneIdx,atStage,Nat.mod_eq_of_lt h17,if_pos h0,nativeLift r j h0]
  rw [hL,lift_regroup]
  let g (k:Nat) := lagNat r k*pool f k
  change (∑ k∈range (nOld r),g k)=_
  rw [←Fin.sum_univ_eq_sum_range g (nOld r)]
  apply Finset.sum_congr rfl
  intro i _
  simp [g,lagNat,i.isLt]

theorem literalLiftUnit (r : Fin 2) : cloneOld r ⬝ᵥ (1:Fin 17→ℝ)=1 := by
  rw [nativeCompactRead]
  simpa [pool,poolNat] using trueCardinalConstant r

#print axioms lift_regroup
#print axioms nativeCompactRead
end ERKPhysical.ClockMesh
