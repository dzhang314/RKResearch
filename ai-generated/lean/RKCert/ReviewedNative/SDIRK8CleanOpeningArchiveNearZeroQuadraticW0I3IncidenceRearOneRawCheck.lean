module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceQ2HeadCheck

@[expose] public section

/-! Candidate rear first coefficient. Only original Q0 at times zero
and one and original stripped Q2 at time one are checked. The old
literal jet's proved head (162+90*b)/13 is folded into small weights. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0I3RearOneRawP (k : Fin 4) : ℤ :=
  (if k=3 then 13 else 1)*(quadraticStrippedCentreQ 0 1 k).1

def quadraticW0I3RearOneRawQ (k : Fin 4) : ℤ :=
  (if k=2 then 13 else 1)*(quadraticStrippedCentreQ 2 2 k).1

def quadraticI3RearOneBeta (p : Fin 4→ℤ) : Fin 4→ℤ :=
  ![p 1-p 3,11*p 0+p 2,p 1+11*p 3,p 2-p 0]

def quadraticW0I3RearOneRawSlot (j : Fin 4) : ℤ :=
  let l:=quadraticW0I3Q0HeadRaw
  let p:=quadraticW0I3RearOneRawP
  let q:=quadraticW0I3RearOneRawQ
  let w:=quadraticI3RearOneBeta
  2160*l j+576*w l j+2*q j+w q j-(18*p j+7*w p j)

theorem quadratic_W0_I3_rear_one_raw_checked :
    quadraticW0I3RearOneRawSlot 0=0 ∧ quadraticW0I3RearOneRawSlot 1=0 ∧
      quadraticW0I3RearOneRawSlot 2=0 ∧ quadraticW0I3RearOneRawSlot 3=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
