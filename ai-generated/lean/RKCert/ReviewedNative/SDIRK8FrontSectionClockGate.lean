module

public import RKCert.ReviewedNative.SDIRK8FrontSectionClockCircuit
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker

set_option maxRecDepth 2048 in
theorem pencil_check (j : Fin 3) : check 25 (2^192) (wedgeC strictC mixedC j) (.atom (core j))=true := by
  fin_cases j <;>decide

theorem original_clock_coefficient {R : Type*} [CommRing R] [Nontrivial R] (u : R) (j : Fin 3) :
    clockComponents (3:R) u u j=IntegerPolyRootReplay.eval (core j) u := by
  simpa only [wedge_read,value] using of_check u (0:R) (pencil_check j)

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
