module

public import CloneScalarNodes

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards Finset Polynomial ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 150000
set_option maxHeartbeats 0

noncomputable def lagNat (r : Fin 2) (j : Nat) : ℝ :=
  if h:j<nOld r then lag univ (site r) (xFresh r) ⟨j,h⟩ else 0

noncomputable def liftReal (f : Nat→ℝ) (j : Nat) : ℝ :=
  if j=0 then f 0 else if j<6 then 0
  else if j=12 ∨ j=13 then (1/2)*f 7
  else if j≥14 then f (j-6)
  else f (j-5)

private theorem zeroRep : Represents (some zeroAddr) (0:ℝ) := by
  have h : v zeroAddr=0 := zero_V
  rw [←h]
  exact immediate _

private theorem oneRep : Represents (some oneAddr) (1:ℝ) := by
  have h : v oneAddr=1 := one_V
  rw [←h]
  exact immediate _

private theorem lagNatRep (r : Fin 2) (i : Nat) (hi : i<nOld r) :
    Represents (scalarInterpolate r.val i) (lagNat r i) := by
  rw [lagNat,dif_pos hi]
  exact nativeLag r ⟨i,hi⟩

private theorem liftRep (r : Fin 2) (j : Nat) (hj : j<14+r.val) :
    Represents (hCode r.val j) (liftReal (lagNat r) j) := by
  have n : nOld r=8+r.val := rfl
  by_cases hz : j=0
  · subst j
    simpa [hCode,physicalLift,liftReal] using
      lagNatRep r 0 (by omega)
  by_cases hrough : j<6
  · simpa only [hCode,physicalLift,liftReal,if_neg hz,if_pos hrough]
      using zeroRep
  by_cases hd : j=12∨j=13
  · have h7:7<nOld r := by omega
    rcases hd with e|e <;> subst j <;>
      simpa [hCode,physicalLift,liftReal,arRef] using mul_rep (literal_rep 1 2) (lagNatRep r 7 h7)
  · have hu : j≠12 := fun h=>hd (.inl h)
    have hv : j≠13 := fun h=>hd (.inr h)
    by_cases oldX : 14≤j
    · have eq : j-6<nOld r := by omega
      simpa [hCode,physicalLift,liftReal,hz,hrough,hu,hv,oldX]
        using lagNatRep r (j-6) eq
    · have eq : j-5<nOld r := by omega
      simpa [hCode,physicalLift,liftReal,hz,hrough,hu,hv,oldX]
        using lagNatRep r (j-5) eq

private theorem liftEq (r : Fin 2) (j : Nat) (hj : j<14+r.val) :
    hCode r.val j=some (liftedHIds[r.val]!)[j]! := by
  have rv : r.val=0∨r.val=1 := by omega
  rcases rv with hr|hr
  · rw [hr]
    by_cases h0 : j<4
    · have t := _root_.of_decide_eq_true (memberTrue liftGate0At0 h0)
      simpa only [Nat.zero_add] using t
    by_cases h4 : j<8
    · have h := _root_.of_decide_eq_true (memberTrue (j:=j-4) liftGate0At4 (by omega))
      rw [Nat.add_sub_of_le (by omega : 4≤j)] at h
      exact h
    by_cases h8 : j<12
    · have h := _root_.of_decide_eq_true (memberTrue (j:=j-8) liftGate0At8 (by omega))
      rw [Nat.add_sub_of_le (by omega : 8≤j)] at h
      exact h
    · have h := _root_.of_decide_eq_true (memberTrue (j:=j-12) liftGate0At12 (by omega))
      rw [Nat.add_sub_of_le (by omega : 12≤j)] at h
      exact h
  · rw [hr]
    by_cases h0 : j<4
    · have t := _root_.of_decide_eq_true (memberTrue liftGate1At0 h0)
      simpa only [Nat.zero_add] using t
    by_cases h4 : j<8
    · have h := _root_.of_decide_eq_true (memberTrue (j:=j-4) liftGate1At4 (by omega))
      rw [Nat.add_sub_of_le (by omega : 4≤j)] at h
      exact h
    by_cases h8 : j<12
    · have h := _root_.of_decide_eq_true (memberTrue (j:=j-8) liftGate1At8 (by omega))
      rw [Nat.add_sub_of_le (by omega : 8≤j)] at h
      exact h
    · have h := _root_.of_decide_eq_true (memberTrue (j:=j-12) liftGate1At12 (by omega))
      rw [Nat.add_sub_of_le (by omega : 12≤j)] at h
      exact h

theorem nativeLift (r : Fin 2) (j : Nat) (hj : j<14+r.val) :
    liftedRead r j=liftReal (lagNat r) j :=
  liftRep r j hj _ (liftEq r j hj)

end ERKPhysical.ClockMesh
