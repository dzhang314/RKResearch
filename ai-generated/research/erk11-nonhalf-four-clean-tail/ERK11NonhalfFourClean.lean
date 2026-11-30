module

/-! Denominator-cleared scalar cores of the four-clean nonhalf chart.
Numerical RK support and real root isolation are handled in README.md. -/@[expose] public section
namespace RKResearch.ERK11NonhalfFourClean
open Lean.Grind
set_option maxHeartbeats 0

theorem earliestIntegralFactor {R : Type} [CommRing R] (q₂ q₁ q₀ r : R)
    (h : 3*q₂*r^4 + 4*q₁*r^3 + 6*q₀*r^2 = 0) :
    r^2*(3*q₂*r^2+4*q₁*r+6*q₀)=0 := by
  grind

theorem earliestDiscriminant {R : Type} [CommRing R] (t y r : R)
    (h : 6*(t-2)*r^2 + 4*(-4*(t-2)-3*y)*r +
      6*(2*(t-2)+3*y-t*y^2)=0) :
    (12*(t-2)*r + 4*(-4*(t-2)-3*y))^2 =
      -32*(t-2)^2-48*(t-2)*y+144*(t-1)^2*y^2 := by
  have e : (12*(t-2)*r + 4*(-4*(t-2)-3*y))^2 -
      (-32*(t-2)^2-48*(t-2)*y+144*(t-1)^2*y^2) =
      24*(t-2)*(6*(t-2)*r^2 + 4*(-4*(t-2)-3*y)*r +
        6*(2*(t-2)+3*y-t*y^2)) := by grind
  rw [h] at e
  grind

theorem backwardPrimitiveIsAutomatic {R : Type} [CommRing R] (t : R) :
    6*(t-2)+12-6*t=0 := by grind

theorem deflatedHankel {R : Type} [CommRing R] (a b c d e v w : R)
    (h₁ : a*v+b*w+c=0)
    (h₂ : b*v+c*w+d=0)
    (h₃ : c*v+d*w+e=0) :
    a*(c*e-d^2)-b*(b*e-c*d)+c*(b*d-c^2)=0 := by
  have hc : c= -a*v-b*w := by grind
  have hd : d= -b*v-c*w := by grind
  have he : e= -c*v-d*w := by grind
  rw [he,hd,hc]
  grind

def projectionAtOrigin {R : Type} [CommRing R] (t : R) : R :=
  -18848+273104*t-1711730*t^2+6127901*t^3-13870964*t^4+
  20661116*t^5-20310764*t^6+12738644*t^7-4635740*t^8+747336*t^9

def jacobiOriginDivisor {R : Type} [CommRing R] (t : R) : R :=
  15-110*t+252*t^2-228*t^3+70*t^4

def projectionBezout {R : Type} [CommRing R] (t : R) : R :=
  -29256374396201449476+171503566210943608702*t
  -239184542258759153056*t^2+92798937039275656840*t^3

def jacobiBezout {R : Type} [CommRing R] (t : R) : R :=
  -36761609423714127433903+478583670162367451785298*t
  -2634489643436010875305176*t^2+8076046819732238259789076*t^3
  -15172478570433268006870916*t^4+17975608078549025250923580*t^5
  -13168188502364689287667576*t^6+5472194804229813442746896*t^7
  -990742663016915889716832*t^8

theorem originBezout {R : Type} [CommRing R] (t : R) :
    projectionAtOrigin t * projectionBezout t +
      jacobiOriginDivisor t * jacobiBezout t = 3263893008215103 := by
  unfold projectionAtOrigin projectionBezout jacobiOriginDivisor jacobiBezout
  grind

theorem originAtDegreeDrop {R : Type} [CommRing R] :
    projectionAtOrigin (2 : R) = 8468064 := by
  unfold projectionAtOrigin
  grind

end RKResearch.ERK11NonhalfFourClean
#print axioms RKResearch.ERK11NonhalfFourClean.earliestIntegralFactor
#print axioms RKResearch.ERK11NonhalfFourClean.earliestDiscriminant
#print axioms RKResearch.ERK11NonhalfFourClean.backwardPrimitiveIsAutomatic
#print axioms RKResearch.ERK11NonhalfFourClean.deflatedHankel
#print axioms RKResearch.ERK11NonhalfFourClean.originBezout
#print axioms RKResearch.ERK11NonhalfFourClean.originAtDegreeDrop
