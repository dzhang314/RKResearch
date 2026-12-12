module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorMiddleScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The empty, strict-hop and zero-mark Hankel words move the
original hop vector by literal finite identities. No polynomial,
cofactor value, or valuation is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil IntegralWord
open ArchiveQ0.FrontSlot

variable {R : Type*} [CommRing R]

private theorem word_empty_cell (g : R) (i j : Fin 4) :
    wordBasis g [] i j=(mass (i.val+j.val+1):R) := rfl

private theorem word_hop_cell (g : R) (i j : Fin 4) :
    wordBasis g [none] i j=
      (mass (i.val+j.val+2):R)-g*(mass (i.val+j.val+1):R) := by
  change (mass (i.val+1+j.val+1):R)-g*(mass (i.val+j.val+1):R)=_
  rw [show i.val+1+j.val+1=i.val+j.val+2 by omega]

private theorem word_mark_cell (g : R) (i j : Fin 4) :
    wordBasis g [some 0] i j=((i.val+1:ℕ):R)*(mass (i.val+j.val+2):R) := by
  change ((i.val+1:ℕ):R)*1*(mass (i.val+1+j.val+1):R)-
    0*(mass (i.val+j.val+1):R)=_
  rw [mul_one,zero_mul,sub_zero,show i.val+1+j.val+1=i.val+j.val+2 by omega]

theorem empty_word_symmetric (g : R) (i j : Fin 4) :
    wordBasis g [] i j=wordBasis g [] j i := by
  rw [word_empty_cell,word_empty_cell,Nat.add_comm i.val j.val]

theorem hop_word_symmetric (g : R) (i j : Fin 4) :
    wordBasis g [none] i j=wordBasis g [none] j i := by
  rw [word_hop_cell,word_hop_cell,Nat.add_comm i.val j.val]

private theorem mark_transpose_sum (g : R) (i j : Fin 4) :
    wordBasis g [some 0] i j+wordBasis g [some 0] j i=wordBasis g [] i j := by
  have hi:=i.isLt
  have hj:=j.isLt
  have h : (mass (i.val+j.val+1):R)=
      ((i.val+j.val+2:ℕ):R)*(mass (i.val+j.val+2):R) := by
    simpa only [Nat.cast_mul] using congrArg (fun k : ℕ=>(k:R))
      (mass_step (j:=i.val+j.val+1) (by omega))
  rw [word_mark_cell,word_mark_cell,word_empty_cell,show j.val+i.val+2=i.val+j.val+2 by omega]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h ⊢
  linear_combination -h

theorem left_push_eq_of_symm (m : Kernels R) (a : Vectors R)
    (h : ∀ i j,m i j=m j i) : leftPush m a=push m a := by
  funext j
  change dotFour a (fun i=>m i j)=dotFour a (m j)
  apply congrArg (dotFour a)
  funext i
  exact h i j

/-- Move the strict-hop word from the vector to the Hankel matrix. -/
theorem empty_push_rear_hop (g x : R) :
    push (wordBasis g []) (rearHop g x)=push (wordBasis g [none]) (rearHead g x) := by
  funext i
  simp [push,dotFour,word_empty_cell,word_hop_cell,rearHop,rearHead,Nat.add_assoc]
  ring

/-- The marked left push of a strict-hop vector. This is the
finite coefficient form of D((t-g)h)=(t-g)Dh+t²h. -/
theorem left_mark_push_rear_hop (g x : R) (i : Fin 4) :
    leftPush (wordBasis g [some 0]) (rearHop g x) i=
      push (wordBasis g [none]) (rearClock g x) i+
      push (wordBasis g [none]) (rearHop g x) i+
      2*g*push (wordBasis g [none]) (rearHead g x) i+
      g^2*push (wordBasis g []) (rearHead g x) i := by
  simp [leftPush,push,dotFour,word_mark_cell,word_hop_cell,word_empty_cell,rearHop,rearHead,
    rearClock,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  ring

/-- Transpose the zero-mark word by the exact factorial step. -/
theorem right_mark_push_rear_hop (g x : R) (i : Fin 4) :
    push (wordBasis g [some 0]) (rearHop g x) i=
      -push (wordBasis g [none]) (rearClock g x) i-
      push (wordBasis g [none]) (rearHop g x) i+
      (1-2*g)*push (wordBasis g [none]) (rearHead g x) i-
      g^2*push (wordBasis g []) (rearHead g x) i := by
  let a:=rearHop g x
  have pair : push (wordBasis g [some 0]) a i+leftPush (wordBasis g [some 0]) a i=
      push (wordBasis g []) a i := by
    calc
      _=dotFour a (fun j=>wordBasis g [some 0] i j+wordBasis g [some 0] j i) := by
        simp only [push,leftPush,dotFour]
        ring
      _=_ := congrArg (dotFour a) (funext (mark_transpose_sum g i))
  change push (wordBasis g [some 0]) (rearHop g x) i+
    leftPush (wordBasis g [some 0]) (rearHop g x) i=push (wordBasis g []) (rearHop g x) i at pair
  rw [empty_push_rear_hop, left_mark_push_rear_hop] at pair
  linear_combination pair

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck
