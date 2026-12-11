module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two moment-push identities for a general opposite opening.
The only bigger index is the auxiliary moment column 4;
all recurrence indices are still in the stock mass budget. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Projected
open IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil

variable {R : Type*} [CommRing R]

private def momentCol (i : Fin 4) (j : ℕ) : R := (mass (i.val+j+1):R)

private theorem empty_col (g : R) (i j : Fin 4) :
    wordBasis g [] i j=momentCol i j.val := by
  change (mass (i.val+j.val+1):R)=_
  rfl

private theorem hop_col (g : R) (i j : Fin 4) :
    wordBasis g [none] i j=momentCol i (j.val+1)-g*momentCol i j.val := by
  change (mass ((i.val+1)+j.val+1):R)-g*(mass (i.val+j.val+1):R)=
    (mass (i.val+(j.val+1)+1):R)-g*(mass (i.val+j.val+1):R)
  rw [show (i.val+1)+j.val+1=i.val+(j.val+1)+1 by omega]

private theorem zero_mark_col (g : R) (i j : Fin 4) :
    wordBasis g [some 0] i j=momentCol i j.val-
      (((j.val+1):ℕ):R)*momentCol i (j.val+1) := by
  have h:=congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=i.val+j.val+1) (by omega))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  change (((i.val+1):ℕ):R)*1*(mass ((i.val+1)+j.val+1):R)-
    0*(mass (i.val+j.val+1):R)=
    (mass (i.val+j.val+1):R)-(((j.val+1):ℕ):R)*(mass (i.val+(j.val+1)+1):R)
  rw [show (i.val+1)+j.val+1=i.val+j.val+1+1 by omega,
    show i.val+(j.val+1)+1=i.val+j.val+1+1 by omega]
  simp only [mul_one,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one]
  linear_combination -h

theorem empty_push_hop (g v : R) :
    push (wordBasis g []) (rearHop g v)=push (wordBasis g [none]) (rearHead g v) := by
  funext i
  simp [push,dotFour,rearHop,rearHead,empty_col,hop_col]
  ring

theorem zero_mark_push_hop (g v : R) :
    push (wordBasis g [some 0]) (rearHop g v)=fun i=>
      -2*push (wordBasis g [none]) (rearHop g v) i+
      (1-3*g)*push (wordBasis g [none]) (rearHead g v) i-
      g^2*push (wordBasis g []) (rearHead g v) i-
      (a1 g v*wordBasis g [none] i 2+2*a2 v*wordBasis g [none] i 3) := by
  funext i
  simp [push,dotFour,rearHop,rearHead,empty_col,hop_col,zero_mark_col]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Projected
