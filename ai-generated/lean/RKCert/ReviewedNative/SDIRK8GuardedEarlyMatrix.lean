module

public import RKCert.ReviewedNative.SDIRK8FifthTapPhysicalMatrix
public import RKCert.ReviewedNative.ScalarFibreGuardedVector
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.RegularMatrix
open IntegerPolyRootReplay ScalarFibreReduction
open DelayedRatio.FifthTaps

variable {K : Type*} [Field K]

def early (g t a : K) : Matrix (Fin 4) (Fin 5) K :=
  let s:=openingAdj g t
  let m:=fourthPair g t (a-g)
  Matrix.of ![![0,0,0,0,0],![t,0,0,0,0],![2*t-s,s,0,0,0],![a-g-m.1-m.2,m.1,m.2,0,0]]

theorem early_eq (d : CellData) (g t a x : K) :
    (Fifth.reconstructed d g t a x).submatrix Fin.castSucc id=early g t a:=by
  ext i j
  fin_cases i <;> rfl

def earlyResidue (t adj m₂₀ m₃₀ m₃₁ m₃₂ : ZP) : Matrix (Fin 4) (Fin 5) ZP :=
  Matrix.of ![![[],[],[],[],[]],![t,[],[],[],[]],![m₂₀,adj,[],[],[]],![m₃₀,m₃₁,m₃₂,[],[]]]

variable {A Q : Type*} [CommRing A] [CommRing Q] {f : A→+*K} {q : A→+*Q}

theorem relabel {x y : K} {z : Q} (px : Presented f q x z) (h : x=y) : Presented f q y z:=h ▸ px

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.RegularMatrix
