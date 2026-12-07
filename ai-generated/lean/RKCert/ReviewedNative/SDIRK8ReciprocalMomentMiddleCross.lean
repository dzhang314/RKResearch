module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRealized
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentNaturality
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact scaled physical middle-clock cross equations.
The denominator is the next/mass cross, not a fitted cofactor.
Once the second strict entry is zero, the common pivot cancels. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R S : Type*} [CommRing R] [CommRing S]

def crossDen (p q : Read3 R) : R := p.n*q.m-q.n*p.m

def crossNum (x : R) (p q : Read3 R) : R :=
  strictSlot x p*q.c-strictSlot x q*p.c

theorem map_crossDen (f : R→+*S) (p q : Read3 R) :
    f (crossDen p q)=crossDen (p.map f) (q.map f) := by
  simp only [crossDen,Read3.map,map_mul,map_sub]

theorem map_crossNum (f : R→+*S) (x : R) (p q : Read3 R) :
    f (crossNum x p q)=crossNum (f x) (p.map f) (q.map f) := by
  simp only [crossNum,Read3.map,map_mul,map_sub,map_strictSlot]

theorem scaled_clock_cross (x c : R) (p q : Read3 R)
    (h : strictSlot x p*q.c-strictSlot x q*p.c=
      c*(strictSlot x p*q.m-strictSlot x q*p.m)) :
    x*c*crossDen p q=crossNum x p q := by
  unfold crossDen crossNum strictSlot
  unfold strictSlot at h
  linear_combination -h

theorem realized_scaled_clocks {x c4 c5 edge : R} {l0 l1 r0 r1 : Head4 R}
    (p : Realized x c4 c5 edge l0 l1 r0 r1) :
    x*c4*crossDen (readPair l0 r0) (readPair l0 r1)=
      crossNum x (readPair l0 r0) (readPair l0 r1) ∧
    x*c5*crossDen (readPair l0 r0) (readPair l1 r0)=
      crossNum x (readPair l0 r0) (readPair l1 r0) :=
  ⟨scaled_clock_cross _ _ _ _ (realized_clocks p).1,
    scaled_clock_cross _ _ _ _ (realized_clocks p).2⟩

/-- The first strict pivot is already paid nonzero. At a zero
second strict entry the scaled physical clock equals C/E. -/
theorem scaled_clock_after_pivot [IsDomain R] (x c : R) (p q : Read3 R)
    (pivot : strictSlot x p≠0) (zero : strictSlot x q=0)
    (fit : x*c*crossDen p q=crossNum x p q) :
    x*c*q.n=q.c := by
  have mass : q.m=x*q.n:=(sub_eq_zero.mp zero).symm
  have den : crossDen p q=strictSlot x p*q.n:=by
    unfold crossDen strictSlot
    rw [mass]
    ring
  have num : crossNum x p q=strictSlot x p*q.c:=by
    simp only [crossNum,zero,zero_mul,sub_zero]
  rw [den,num] at fit
  apply mul_left_cancel₀ pivot
  linear_combination fit

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
