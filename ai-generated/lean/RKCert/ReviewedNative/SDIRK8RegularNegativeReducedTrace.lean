module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactTrace
public import RKCert.ReviewedNative.SDIRK8RegularOpeningDiscriminantCircuit
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource Primitive.Occupied

def graphfour : Circuit := intC 4
def grapheight : Circuit := intC 8
def graphred0 : Circuit := .mul grapheight graphQ0J3
def graphred1 : Circuit := .mul graphfour graphr1
def graphred2s : Circuit := .mul graphQ2 graphsigma2
def graphred2Tail : Circuit := .mul graphred2s graphJ
def graphred2 : Circuit := .mul graphtwo graphred2Tail
def graphred3 : Circuit := .mul graphQ3 graphsigma3
def graphredsum01 : Circuit := .add graphred0 graphred1
def graphredsum012 : Circuit := .add graphredsum01 graphred2
def graphredtrace : Circuit := .add graphredsum012 graphred3

/-- On coincident fourth clocks the two evaluations of the cubic agree.
This polynomial identity expresses that fact without dividing by a clock
minor or assuming its nonvanishing. The first argument of graphredtrace
is the normalized opening; the first argument of the literal trace is
the diagonal. -/
theorem reduced_trace_difference {R : Type*} [CommRing R] [Nontrivial R] (g u : R) :
    4*Kronecker.value g u negativeTraceC-Kronecker.value u g graphredtrace =
      (2*Kronecker.value g u (negativeCubicCList.getD 2 (intC 0))*
          Kronecker.value g u negativeJ+
        3*Kronecker.value g u (negativeCubicCList.getD 3 (intC 0))*
          (Kronecker.value g u negativeS-2*Kronecker.value g u negativeJ))*
      ((Kronecker.value g u negativeS)^2-
        4*Kronecker.value g u negativeT*Kronecker.value g u negativeJ) := by
  simp only [graphredtrace,graphredsum012,graphredsum01,graphred3,graphred2,graphred2Tail,
    graphred2s,graphred1,graphred0,graphr1,graphQ1sigma,graphQ0J3,graphsigma3,graphsigma2,
    graphsigma,graphJS,graphJ3,graphJ2,graphfour,grapheight,graphtwo,graphJ,graphS,graphQ0,
    graphQ1,graphQ2,graphQ3,traceColumnJ_read,traceColumnS_read,traceColumnQ0_read,
    traceColumnQ1_read,traceColumnQ2_read,traceColumnQ3_read,negativeTraceC,
    Kronecker.value,powC_value,intC_value,Int.cast_ofNat]
  ring

/-- Apply the trace identity only after paying the actual discriminant.
The later residue nonvanishing test does not impose G on a residue root. -/
theorem reduced_trace_zero {K : Type*} [Field K] (g u : K)
    (G0 : regularValue g u=0) (N0 : negativeTrace g u=0) :
    Kronecker.value u g graphredtrace=0 := by
  have disc := regular_discriminant g u
  rw [G0,mul_zero] at disc
  obtain ⟨j,s,t⟩ := negative_JST_read g u
  have e := reduced_trace_difference g u
  simpa only [j,s,t,disc,negative_literal_trace_read,N0,mul_zero,zero_sub,neg_eq_zero] using e

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
