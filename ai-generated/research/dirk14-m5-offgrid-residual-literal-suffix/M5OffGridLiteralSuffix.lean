module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5OffGridLiteralSuffix

open Lean.Grind

variable {R : Type} [CommRing R]

theorem twoCleanQuartic (a b : R) :
    b^4*(5*a-3*b)*(2*b-a) + b^3*(2*a-b)*(3*a*a-5*a*b) =
      6*b^3*(a-b)^3 := by
  grind only

theorem localD3RatioCleared (γx γz gx gz x delta : R)
    (h : γx*gx + γz*gz = 0)
    (k : γx*x^3 + 6*γz*delta = 0) :
    γz*(6*delta*gx - x^3*gz)=0 := by
  have hh := congrArg (fun v : R => x^3*v) h
  have kk := congrArg (fun v : R => gx*v) k
  grind only

theorem literalTwoTapCleared (x z T D delta : R)
    (h1 : 2*(x*T+z*D)=z*z)
    (h2 : 3*(x*x*T+z*z*D)=z*z*z+3*delta) :
    6*z*(z-x)*D=2*z^3-3*x*z^2+6*delta ∧
    6*x*(z-x)*T=z^3-6*delta := by
  have h11 := congrArg (fun v : R => 3*x*v) h1
  have h12 := congrArg (fun v : R => 3*z*v) h1
  have h22 := congrArg (fun v : R => 2*v) h2
  grind only

theorem rawCubicRecurrenceCleared (x z T D delta : R)
    (h1 : 2*(x*T+z*D)=z*z)
    (h2 : 3*(x*x*T+z*z*D)=z*z*z+3*delta) :
    12*(x^3*T+z^3*D)-3*z^4 = z^3*(z-2*x)+12*(x+z)*delta := by
  have i := congrArg (fun v : R => 6*x*z*v) h1
  have j := congrArg (fun v : R => 4*(x+z)*v) h2
  grind only

theorem firstCleanTapPrimitiveCleared (a z : R) :
    3*a^4-4*(a+z)*a^3+6*(a*z)*a^2=a^3*(2*z-a) := by
  grind only

end RKResearch.DIRK14.M5OffGridLiteralSuffix

#print axioms RKResearch.DIRK14.M5OffGridLiteralSuffix.twoCleanQuartic
#print axioms RKResearch.DIRK14.M5OffGridLiteralSuffix.localD3RatioCleared
#print axioms RKResearch.DIRK14.M5OffGridLiteralSuffix.literalTwoTapCleared
#print axioms RKResearch.DIRK14.M5OffGridLiteralSuffix.rawCubicRecurrenceCleared
#print axioms RKResearch.DIRK14.M5OffGridLiteralSuffix.firstCleanTapPrimitiveCleared
