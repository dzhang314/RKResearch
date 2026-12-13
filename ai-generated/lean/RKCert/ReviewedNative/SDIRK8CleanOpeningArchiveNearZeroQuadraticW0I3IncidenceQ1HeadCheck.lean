module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceQ2HeadCheck

@[expose] public section

/-! Four linear raw comparisons for the W=0 forward cubic head.
No new literal values or characteristic-prime projection. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0I3Q1HeadRaw (k : Fin 4) : ℤ :=
  (quadraticStrippedCentreQ 1 1 k).1

theorem quadratic_W0_I3_q1_head_four_linear :
    let p:=quadraticW0I3Q0HeadRaw
    let q:=quadraticW0I3Q1HeadRaw
    4*q 0=22*p 0-3*p 1-3*p 3 ∧
      4*q 1=22*p 1-27*p 0-3*p 2 ∧
      4*q 2=22*p 2+3*p 1+27*p 3 ∧
      4*q 3=22*p 3+3*p 2+3*p 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
