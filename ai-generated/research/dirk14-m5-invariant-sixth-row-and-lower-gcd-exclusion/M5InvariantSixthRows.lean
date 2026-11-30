module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantSixthRows

open Lean.Grind

variable {R : Type} [CommRing R]

theorem dividedDifferenceStraighten (r s t u A B m p n v w : R)
    (h₀ : w=(r+2)*A*m+s*B*n)
    (h₁ : v=(r+1)*A*p+s*B*m)
    (h₂ : m=w-u*v)
    (h₃ : (r+2-s)*n=(r+2)*t*m)
    (h₄ : (r+1-s)*m=(r+1)*t*p) :
    (r+2-s)*t*m =
      (r+2-s)*((r+2)*A*t-u*A*(r+1-s)-u*s*B*t)*m
          + s*B*(r+2)*t*t*m := by
  have h3 := congrArg (fun x : R => s*B*t*x) h₃
  have h4 := congrArg (fun x : R => (r+2-s)*u*A*x) h₄
  grind only

theorem twiceQuadraticLead (a b c : R)
    (h₃ : 9*a+3*b+c=0) (h₄ : 16*a+4*b+c=0)
    (h₅ : 25*a+5*b+c=0) : 2*a=0 := by
  calc
    2*a = (25*a+5*b+c)-2*(16*a+4*b+c)+(9*a+3*b+c) := by grind only
    _ = 0 := by rw [h₃, h₄, h₅]; grind only

theorem mixedQuadratic (l s r A B : R) :
    (l+1)*(A*(l+1-s)+B)-r*(l+1-s)*(A*(l-s)+B) =
      (1-r)*A*l^2
        +(A*(2-s)+B-r*(A*(1-2*s)+B))*l
        +A*(1-s)+B-r*(A*(s^2-s)+B*(1-s)) := by
  grind only

theorem mixedSameClock (l s A B : R) :
    (l+1)*(A*(l+1-s)+B)-(l+1-s)*(A*(l-s)+B) =
        A*(1+s)*(l+1-s)+s*B := by
  grind only

theorem sameClockScalarFactor (w₁ w₂ e₁ e₂ p r : R) :
    w₁*(e₂*p+w₂*r)-w₂*(e₁*p+w₁*r)=(w₁*e₂-w₂*e₁)*p := by
  grind only

theorem noReciprocalAffine (a b c : R)
    (h₁ : 3*(a+b)=c)
    (h₂ : 4*(2*a+b)=c)
    (h₃ : 5*(3*a+b)=c) : c=0 := by
  have H₁ := congrArg (fun x : R => 10*x) h₁
  have H₂ := congrArg (fun x : R => 15*x) h₂
  have H₃ := congrArg (fun x : R => 6*x) h₃
  grind only

def D : List Int := [1,-27,225,-825,1485,-1287,429]
def R0 : List Int := [5670,-78750,375375,-800415,783783,-287001]
def R1 : List Int := [68040,-850500,3742200,-7484400,6949800,-2432430]

def hor (f : List Int) (a : Int) : Int :=
  f.foldr (fun c r => c+a*r) 0

def guardProducts (p : Int) (a : List Int) : List Int :=
  [D,R0,R1].map (fun f => a.foldl (fun z t => z*hor f t % p) 1)

theorem fixedFirstProducts :
    guardProducts 1237 [184,435,507,731,803,1054]=[0, 782, 548] := by
  decide

theorem dormantAtTwiceClock : (35*2^3-60*2^2+30*2-4 : Int)=96 := by
  decide

end RKResearch.DIRK14.M5InvariantSixthRows

#print axioms RKResearch.DIRK14.M5InvariantSixthRows.dividedDifferenceStraighten
#print axioms RKResearch.DIRK14.M5InvariantSixthRows.mixedQuadratic
#print axioms RKResearch.DIRK14.M5InvariantSixthRows.noReciprocalAffine
#print axioms RKResearch.DIRK14.M5InvariantSixthRows.fixedFirstProducts
