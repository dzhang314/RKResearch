module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.AnchoredQuintic

open Lean.Grind

variable {K : Type} [CommRing K]

theorem leadingFactorAtOrigin (k inv t : K)
    (unit : inv*k=1) (h : t*k=0) : t=0 := by
  have c := congrArg (fun z : K => inv*z) h
  grind only

theorem monicMultipliersAgree (x a b t : K) :
    (x-a)*(x-b)*t-x*x*t =
      (-(a+b)*x+a*b)*t := by grind only

end RKResearch.DIRK14.M5.AnchoredQuintic

#print axioms RKResearch.DIRK14.M5.AnchoredQuintic.leadingFactorAtOrigin
#print axioms RKResearch.DIRK14.M5.AnchoredQuintic.monicMultipliersAgree
