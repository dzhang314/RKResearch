module

public import RKCert.ReviewedNative.SDIRK8PhysicalFiveTrilinears
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.FiveFlag
open GradedPathHeight ShiftedWords Accelerated CubicReads CenteredRead
variable {K : Type*} [Field K]

theorem erase_front (g t : K) (pre tail : List (Letter K)) (z : K) :
    oneRead g t (pre++(.mark z::tail))=
      oneRead g t (pre++(.mark 0::tail))-z*oneRead g t (pre++tail) := by
  have del (h : List (Letter K)) :
      model (h++(pre++(.mark z::tail))) 1=model (h++(pre++(.mark 0::tail))) 1-
        z*model (h++(pre++tail)) 1:=by
    simpa only [List.append_assoc] using delete_mark (h++pre) tail z 1
  unfold oneRead
  rw [del,del]
  ring

def shorter (c d : Option K) : List (Option K) := [none,c,d,none]

theorem erase_flag (g t : K) (long : Bool) (z : K) (c d : Option K) :
    front g t (flagWord long (some z) c d)=front g t (flagWord long (some 0) c d)-
      z*front g t (shorter c d) := by
  cases long
  · exact erase_front g t [.hop g] [markCode g c,markCode g d,.hop g] z
  · exact erase_front g t [] [.hop g,markCode g c,markCode g d,.hop g] z

def homogeneous (R : List (Option K)→K) (long : Bool) (D A c d : K) :=
  R (flagWord long none none none) *
    (D*R (flagWord long (some 0) (some c) (some d))-A*R (shorter (some c) (some d)))-
  (D*R (flagWord long (some 0) none none)-A*R (shorter none none))*R (flagWord long none (some c) (some d))

/-- This equality includes D=0: the measured pair is (0,0) on
that fibre. No homogeneous point with a nonzero numerator is added. -/
theorem scale_phi (g t : K) (long : Bool) (D A a c d : K) (paid : A=a*D) :
    homogeneous (front g t) long D A c d=D*phi (front g t) long a c d := by
  unfold homogeneous phi
  rw [erase_flag g t long a (some c) (some d),erase_flag g t long a none none,paid]
  ring

end RKResearch.Certified.Graded.DepthEight.FiveFlag
