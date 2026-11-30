module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4LateHeadExclusion

open Lean.Grind

variable {R : Type} [CommRing R]

theorem linearQuotientOfQuadraticAtRoot (y z a b c : R)
    (atRoot : a*z*z+b*z+c=0) :
    a*y*y+b*y+c=(y-z)*(a*y+b+a*z) := by
  grind only

theorem anchoredShadow (t h u v p x a alpha delta gamma : R)
    (factor : v+t*h*(alpha+delta*x)=gamma*x*(x-a)) :
    t*h*u+p*v=t*h*(u-(alpha+delta*x)*p)+gamma*x*(x-a)*p := by
  have h₁ := congrArg (fun r : R => p*r) factor
  grind only

theorem activePoleJet (o' q' q r r' w : R)
    (jet : q*r'=o'-q'*r+w*r) :
    (o'-q'*r-q*r')+w*r=0 := by
  grind only

theorem threeSiteAffineDifference (a b c p q : R) :
    (b-a)*(p+q*c)-(c-a)*(p+q*b)+(c-b)*(p+q*a)=0 := by
  grind only

end RKResearch.DIRK14.M4LateHeadExclusion

#print axioms RKResearch.DIRK14.M4LateHeadExclusion.linearQuotientOfQuadraticAtRoot
#print axioms RKResearch.DIRK14.M4LateHeadExclusion.anchoredShadow
#print axioms RKResearch.DIRK14.M4LateHeadExclusion.activePoleJet
