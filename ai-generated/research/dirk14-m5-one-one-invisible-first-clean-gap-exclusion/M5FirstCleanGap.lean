module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5FirstCleanGap

open Lean.Grind

variable {R : Type} [CommRing R]

theorem clearedAnchorCoefficient (lam X xi F Fnext j Gj : R)
    (parameter : X=lam*xi)
    (unshifted : (1-(j+1)*lam)*F+lam*xi*(j+1)*Fnext=Gj) :
    (1-(j+1)*lam)*F+X*(j+1)*Fnext=Gj := by
  rw [parameter]
  exact unshifted

theorem literalShadowSample (r a xi lam X q f s : R)
    (parameter : X=lam*xi)
    (shape : f=r*(r-a)*q)
    (sval : s=(r-xi)*q) :
    (lam*r-X)*f=lam*r*(r-a)*s := by
  have h₁ := congrArg (fun z : R => (lam*r-X)*z) shape
  have h₂ := congrArg (fun z : R => lam*r*(r-a)*z) sval
  have h₃ := congrArg (fun z : R => z*r*(r-a)*q) parameter
  grind only

theorem degreeCensus :
    (72:Nat)-5-36=31 ∧ 6+5+4+3+2+1=21 ∧ 31-21=10 ∧ 6*5*4=120 := by
  decide

end RKResearch.DIRK14.M5FirstCleanGap

#print axioms RKResearch.DIRK14.M5FirstCleanGap.clearedAnchorCoefficient
#print axioms RKResearch.DIRK14.M5FirstCleanGap.literalShadowSample
