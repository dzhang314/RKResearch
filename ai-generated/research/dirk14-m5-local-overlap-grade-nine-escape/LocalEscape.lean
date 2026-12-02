module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.LocalEscape

open Lean.Grind

theorem poleEliminatesConstant {K : Type} [CommRing K]
    (x τ b ell : K) (hx : x=τ) (hp : (x-τ)*b=ell) : ell=0 := by grind only

theorem zeroRowTauTap {K : Type} [CommRing K]
    (a τ m n : K) (h1 : τ*m+a*n=0) (h2 : τ*τ*m+a*a*n=0) :
    τ*(τ-a)*m=0 := by grind only

theorem onlyDiagonalNoTwoOrders {K : Type} [CommRing K]
    (x d : K) (h1 : 2*d*x=x*x) (h2 : 3*d*x*x=x*x*x) :
    x*x*x=0 := by
  have h3 := congrArg (fun t : K => t*x) h1
  grind only

end RKResearch.DIRK14.M5.LocalEscape

#print axioms RKResearch.DIRK14.M5.LocalEscape.poleEliminatesConstant
#print axioms RKResearch.DIRK14.M5.LocalEscape.zeroRowTauTap
#print axioms RKResearch.DIRK14.M5.LocalEscape.onlyDiagonalNoTwoOrders
