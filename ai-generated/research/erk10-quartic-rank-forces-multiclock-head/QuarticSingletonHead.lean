module

public import Init

/-! Denominator-cleared scalar gates for the singleton reverse head at
quartic rank four. Physical scan, strict conjugacy and rank accounting
are proved in the accompanying note. -/

@[expose] public section
namespace RKCert.ReviewedNative.ERK10QuarticSingletonHead
open Lean.Grind
variable {K : Type} [CommRing K]

def det3 (a b c d e f g h i : K) : K :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def det4 (a b c d e f g h i j k l m n o p : K) : K :=
  a*det3 f g h j k l n o p - b*det3 e g h i k l m o p
    + c*det3 e f h i j l m n p - d*det3 e f g i j k m n o

theorem ordinaryCleared (q y : K) :
    let d : K := 3-2*q
    det4 2 (2*q) 2 (y^2)
      3 (3*q^2) 2 (y^3)
      (4*d) (4*d*q^3) (2*d+2*(q-1)*(y-1)) (d*y^4)
      d (q^2*d^2) (-2*(y-1)) 0 =
    12*d*q*y^2*(y-q)^2*(q-1)*(y-1) := by
  simp only [det4, det3]
  grind only

theorem maskedTap (a b r q : K)
    (h₁ : a+q*b = -r) (h₂ : 3*a+3*q^2*b = -2*r) :
    3*q*(q-1)*b = r := by grind only

theorem maskedThirdRead (a b r q : K)
    (h₁ : a+q*b = -r) (h₂ : 3*q*(q-1)*b = r) :
    3*(a+q^3*b) = (q-2)*r := by grind only

theorem maskedFourthRead (a b r q : K)
    (h₁ : a+q*b = -r) (h₂ : 3*q*(q-1)*b = r) :
    3*(a + q^2*(3-2*q)*b) = -2*(q+1)*r := by grind only

theorem maskedDoubled (q alpha nu : K) (h₁ : 3*alpha = q-2)
    (h₂ : 3*nu = -(q+1)) (h₃ : 2*alpha = -1 - (q-1)*nu) :
    q*(q-2) = 0 := by
  grind only

theorem repeatedState (a r y l : K)
    (h₁ : 2*a+2*r = y^2*l) (h₂ : 3*a+2*r = y^3*l) :
    2*r = y^2*(3-2*y)*l := by grind only

end RKCert.ReviewedNative.ERK10QuarticSingletonHead
#print axioms RKCert.ReviewedNative.ERK10QuarticSingletonHead.ordinaryCleared
#print axioms RKCert.ReviewedNative.ERK10QuarticSingletonHead.maskedDoubled
