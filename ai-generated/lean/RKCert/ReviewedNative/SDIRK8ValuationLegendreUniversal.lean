module

public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate00
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate01
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate02
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate03
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate04
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate05
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate06
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate07
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate08
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate09
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate10
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate11
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate12
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate13
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate14
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate15
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate16
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate17
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate18
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate19
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate20
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate21
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreGate22
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Packed
open IntegerPolyRootReplay IntegerPolyRootReplay.DiagonalGrid IntegerPolyRootReplay.Kronecker
open Expressions Tensor RegularClock.KroneckerSource

theorem all_gates (i : Fin 23) :
    check 59 base (slice (i.val:ℤ) left) (slice (i.val:ℤ) (right coefficients))=true := by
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

theorem full_identity {K : Type*} [Field K] [CharZero K] (g u v : K) :
    rawCofactor g u v=1024*g^6*(u-v)*guard u*guard v*tensorValue g (u+v) (u*v) coefficients :=
  identity_of_grid g u v (fun i=>of_check u v (all_gates i))

end RKResearch.Certified.Graded.DepthNine.Legendre.Packed
