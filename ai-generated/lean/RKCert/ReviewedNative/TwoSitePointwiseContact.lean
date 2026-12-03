module

public import RKCert.ReviewedNative.TwoSiteQuadraticMomentGate
public import Mathlib.Algebra.Field.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.TwoSiteSquare
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Both the measured numerator and coefficient are linear in the true
seven-entry jet. In particular the same scalar normalization cancels. -/
def massCoeff (T : Jet R) (g B h j : R) := (h-j)*markRead T g B j
def cornerRead (T : Jet R) (g B h j : R) :=
  massCoeff T g B h j*kappa g h+2*contact g B j h*(T.y1-j*T.y0)

/-- The recovered defect multiplied by its original starting coordinate.
Neither that coordinate, a contact, nor a divided difference is inverted. -/
theorem weighted_corner {r z h Y d : I→R} {g B : R} {i j : I} (ne : i≠j)
    (defect : d i=kappa g (h i)*z i+2*Y i)
    (off : ∀ l,r l≠0 → l≠i → l≠j → h l=0 ∨ donor g B (h l)=0)
    (supp : ∀ l,l≠i → l≠j → r l*Y l=0) :
    massCoeff (measured r z h Y) g B (h i) (h j)*d i=
      cornerRead (measured r z h Y) g B (h i) (h j)*z i := by
  have m : markRead (measured r z h Y) g B (h j)=r i*z i*contact g B (h j) (h i):=
    (mark_paid r z h Y g B _).trans (contact_read off)
  have a : (measured r z h Y).y0=r i*Y i+r j*Y j:=sum_at_two ne supp
  have b : (measured r z h Y).y1=h i*(r i*Y i)+h j*(r j*Y j):=
    sum_at_two ne (fun l li lj=>by rw [supp l li lj,mul_zero])
  simp only [cornerRead,massCoeff,m,a,b,defect]
  ring

/-- A fixed, explicitly known solution to the homogeneous scalar read
can be used without dividing by an output weight. -/
theorem recover_weighted {K : Type*} [Field K] {m n d z q : K} (unit : m≠0)
    (fit : m*q=n) (physical : m*d=n*z) : d=q*z := by
  apply mul_left_cancel₀ unit
  rw [physical,←fit,mul_assoc]

end RKResearch.Certified.TwoSiteSquare
