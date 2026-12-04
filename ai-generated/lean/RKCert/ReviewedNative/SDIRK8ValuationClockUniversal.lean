module

public import RKCert.ReviewedNative.SDIRK8ClockFirstRatioTensorDegree
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate00
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate01
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate02
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate03
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate04
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate05
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate06
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate07
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate08
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate09
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate10
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate11
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate12
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate13
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate14
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate15
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate16
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate17
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate18
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate19
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate20
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate21
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate22
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate23
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate24
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate25
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate26
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate27
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate28
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate29
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate30
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate31
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate32
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate33
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate34
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate35
public import RKCert.ReviewedNative.SDIRK8ValuationClockGate36

import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
open IntegerPolyRootReplay.Kronecker KroneckerSource

theorem slice_certificates (i : Fin 37) :
    check 85 base (integralC (i.val:ℤ)) (scaledC (i.val:ℤ) coefficients)=true := by
  fin_cases i
  · exact gate0
  · exact gate1
  · exact gate2
  · exact gate3
  · exact gate4
  · exact gate5
  · exact gate6
  · exact gate7
  · exact gate8
  · exact gate9
  · exact gate10
  · exact gate11
  · exact gate12
  · exact gate13
  · exact gate14
  · exact gate15
  · exact gate16
  · exact gate17
  · exact gate18
  · exact gate19
  · exact gate20
  · exact gate21
  · exact gate22
  · exact gate23
  · exact gate24
  · exact gate25
  · exact gate26
  · exact gate27
  · exact gate28
  · exact gate29
  · exact gate30
  · exact gate31
  · exact gate32
  · exact gate33
  · exact gate34
  · exact gate35
  · exact gate36

theorem full_clock_identity {K : Type*} [Field K] [CharZero K] (g u v : K) :
    integralCofactor g u v=10070523904*(integralGuard g u v)^3*tensorValue g (u+v) (u*v) coefficients := by
  apply all_of_slices
  intro i
  simpa only [original_value,scaledC_value,Int.cast_natCast] using (of_check g v (slice_certificates i))

end RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
