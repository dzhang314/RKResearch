module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationReject
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSymmetry
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection2706
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection9090
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection1068
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection3445
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection3691
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection4689
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection5990
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection3823
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection6273
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSection8782
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open RegularClock.FrontClock
open Polynomial IntegerPolyRootReplay

local instance : Fact (Nat.Prime 9437) := ⟨prime⟩

def rows0 : Fin 2→SectionData := ![section2706,section9090]

private theorem site0_unoccupied {K : Type*} [Field K] [CharZero K] (g u : K)
    (pole0 : openingPole u 0=0) (D0 : Split337.carrier g u=0) :
    rawFourthClockRow false g u u (1+(0:K)*u)≠0 := by
  suffices h : rawFourthClockRow false g u u (1+((0:Fin 3).val:K)*u)≠0 by simpa using h
  refine reject_site_of_sections (0:Fin 3) false rows0 4
    (by decide) (by decide) (by decide) (by decide) ?_ g u pole0 D0
  intro i
  fin_cases i
  · exact section2706_checked
  · exact section9090_checked

def rows1 : Fin 5→SectionData := ![section1068,section3445,section3691,section4689,section5990]

private theorem site1_unoccupied {K : Type*} [Field K] [CharZero K] (g u : K)
    (pole0 : openingPole u 1=0) (D0 : Split337.carrier g u=0) :
    rawFourthClockRow false g u u (1+(1:K)*u)≠0 := by
  suffices h : rawFourthClockRow false g u u (1+((1:Fin 3).val:K)*u)≠0 by simpa using h
  refine reject_site_of_sections (1:Fin 3) false rows1 1
    (by decide) (by decide) (by decide) (by decide) ?_ g u pole0 D0
  intro i
  fin_cases i
  · exact section1068_checked
  · exact section3445_checked
  · exact section3691_checked
  · exact section4689_checked
  · exact section5990_checked

def rows2 : Fin 3→SectionData := ![section3823,section6273,section8782]

private theorem site2_unoccupied {K : Type*} [Field K] [CharZero K] (g u : K)
    (pole0 : openingPole u 2=0) (D0 : Split337.carrier g u=0) :
    rawFourthClockRow false g u u (1+(2:K)*u)≠0 := by
  suffices h : rawFourthClockRow false g u u (1+((2:Fin 3).val:K)*u)≠0 by simpa using h
  refine reject_site_of_sections (2:Fin 3) false rows2 2
    (by decide) (by decide) (by decide) (by decide) ?_ g u pole0 D0
  intro i
  fin_cases i
  · exact section3823_checked
  · exact section6273_checked
  · exact section8782_checked


theorem shared_raw_unoccupied {K : Type*} [Field K] [CharZero K] (rev : Bool) (j : Fin 3) (g u : K)
    (pole0 : openingPole u j=0) (D0 : Split337.carrier g u=0) :
    rawFourthClockRow rev g u u (1+(j.val:K)*u)≠0 := by
  have front : rawFourthClockRow false g u u (1+(j.val:K)*u)≠0 := by
    fin_cases j
    · simpa using site0_unoccupied g u pole0 D0
    · simpa using site1_unoccupied g u pole0 D0
    · simpa using site2_unoccupied g u pole0 D0
  cases rev
  · exact front
  · rw [shared_raw_reverse]
    exact front

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
