module

public import RKCert.ReviewedNative.ClockPolynomialMoments
public import RKCert.ReviewedNative.SDIRK8OneTwoSourceSquares

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open CubicReads FrontRead ClockPolynomialMoments
variable {K : Type*} [Field K]

def earlyQuartic (g a b t : K) := (t^2-4*g*t+2*g^2)*(t^2-a*t+b)
def cubicTap (g t : K) := sourceEll g (t-g)
def quarticCoeffs (g a b : K) : List K :=
  [2*g^2*b,-2*g^2*a-4*g*b,2*g^2+4*g*a+b,-4*g-a,1]
def squareCoeffs (g : K) : List K :=
  [36*g^6,-216*g^5,432*g^4,-336*g^3,117*g^2,-18*g,1]

theorem quartic_horner (g a b t : K) : horner t (quarticCoeffs g a b)=earlyQuartic g a b t := by
  simp only [horner,quarticCoeffs,earlyQuartic]
  ring

theorem square_horner (g t : K) : horner t (squareCoeffs g)=(cubicTap g t)^2 := by
  simp only [horner,squareCoeffs,cubicTap,sourceEll,donorP]
  ring

theorem tap_coordinates (g t : K) : cubicTap g t=6*g^3-18*g^2*t+9*g*t^2-t^3 := by
  dsimp [cubicTap,sourceEll,donorP]
  ring

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
