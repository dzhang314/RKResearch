module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData

@[expose] public section

/-! The true leading q₂/q₀ relation of the width-five incidence core.
These are eight canonical signed atoms and four small linear
equalities; no row, suffix, packed expression or tape is copied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0I3Q0HeadRaw (k : Fin 4) : ℤ :=
  (quadraticStrippedCentreQ 0 0 k).1

def quadraticW0I3Q2HeadRaw (k : Fin 4) : ℤ :=
  (quadraticStrippedCentreQ 2 1 k).1

theorem quadratic_W0_I3_q2_head_four_linear :
    let p:=quadraticW0I3Q0HeadRaw
    let q:=quadraticW0I3Q2HeadRaw
    2*q 0=12*p 0+p 1-p 3 ∧ 2*q 1=12*p 1+11*p 0+p 2 ∧
      2*q 2=12*p 2+p 1+11*p 3 ∧ 2*q 3=12*p 3+p 2-p 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
