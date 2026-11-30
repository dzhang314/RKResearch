module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4NoHeadExtra

open Lean.Grind

variable {R : Type} [CommRing R]

theorem shadowLeadingCancellation (t b x xi s s3 s2 s1 s0 : R)
    (leading : t*b=s3) :
    t*(x-xi)*(b*x^2+s)- (s3*x^3+s2*x^2+s1*x+s0)
     = -(t*b*xi+s2)*x^2+(t*s-s1)*x-t*s*xi-s0 := by
  have h := congrArg (fun v : R => v*x^3) leading
  grind only

theorem noIntermediatePath (a b r p ap ac aa : R)
    (adv : ap=r*p) (clockAdv : ac=a*r*p) (second : aa=0)
    (comm : b*ap-ac-aa=0) :
    (b-a)*(r*p)=0 := by grind only

theorem actualGradeCap :
    (6:Nat)=4+2 ∧ (7:Nat)=6+1 ∧ 4<7-1 ∧
    4+1=5 ∧ 4+2=6 := by decide

end RKResearch.DIRK14.M4NoHeadExtra

#print axioms RKResearch.DIRK14.M4NoHeadExtra.shadowLeadingCancellation
#print axioms RKResearch.DIRK14.M4NoHeadExtra.noIntermediatePath
