module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeTraceComponents
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource RegularClock.FrontClock.Split337

def graphJ : Circuit := tensorCircuit traceColumnJ
def graphS : Circuit := tensorCircuit traceColumnS
def graphT : Circuit := tensorCircuit traceColumnT
def graphQ0 : Circuit := tensorCircuit traceColumnQ0
def graphQ1 : Circuit := tensorCircuit traceColumnQ1
def graphQ2 : Circuit := tensorCircuit traceColumnQ2
def graphQ3 : Circuit := tensorCircuit traceColumnQ3
def graphtwo : Circuit := intC 2
def graphthree : Circuit := intC 3
def graphJ2 : Circuit := .mul graphJ graphJ
def graphJ3 : Circuit := .mul graphJ2 graphJ
def graphJS : Circuit := .mul graphtwo graphJ
def graphsigma : Circuit := .sub graphS graphJS
def graphtauTail : Circuit := .sub graphT graphS
def graphtau : Circuit := .add graphtauTail graphJ
def graphsigma2 : Circuit := .mul graphsigma graphsigma
def graphsigma3 : Circuit := .mul graphsigma2 graphsigma
def graphtauJ : Circuit := .mul graphtau graphJ
def graphtwoTauJ : Circuit := .mul graphtwo graphtauJ
def graphsigmaTauJ : Circuit := .mul graphsigma graphtauJ
def graphthreeSigmaTauJ : Circuit := .mul graphthree graphsigmaTauJ
def graphr2Tail : Circuit := .sub graphsigma2 graphtwoTauJ
def graphr3Tail : Circuit := .sub graphsigma3 graphthreeSigmaTauJ
def graphQ0J3 : Circuit := .mul graphQ0 graphJ3
def graphr0 : Circuit := .mul graphtwo graphQ0J3
def graphQ1sigma : Circuit := .mul graphQ1 graphsigma
def graphr1 : Circuit := .mul graphQ1sigma graphJ2
def graphQ2sigma : Circuit := .mul graphQ2 graphr2Tail
def graphr2 : Circuit := .mul graphQ2sigma graphJ
def graphr3 : Circuit := .mul graphQ3 graphr3Tail
def graphsum01 : Circuit := .add graphr0 graphr1
def graphsum012 : Circuit := .add graphsum01 graphr2
def graphtrace : Circuit := .add graphsum012 graphr3

/-- Recombine the same seven small literal inputs with reversed variable order. -/
theorem compact_literal_read {R : Type*} [CommRing R] [Nontrivial R] (g u : R) :
    Kronecker.value u g graphtrace=Kronecker.value g u negativeTraceC := by
  simp only [graphtrace, graphsum012, graphsum01, graphr3, graphr2, graphQ2sigma, graphr1, graphQ1sigma, graphr0, graphQ0J3, graphr3Tail, graphr2Tail, graphthreeSigmaTauJ, graphsigmaTauJ, graphtwoTauJ, graphtauJ, graphsigma3, graphsigma2, graphtau, graphtauTail, graphsigma, graphJS, graphJ3, graphJ2, graphthree, graphtwo, graphQ3, graphQ2, graphQ1, graphQ0, graphT, graphS, graphJ, traceColumnJ_read, traceColumnS_read, traceColumnT_read, traceColumnQ0_read, traceColumnQ1_read, traceColumnQ2_read, traceColumnQ3_read, negativeTraceC, Kronecker.value, powC_value, intC_value, Int.cast_ofNat]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
