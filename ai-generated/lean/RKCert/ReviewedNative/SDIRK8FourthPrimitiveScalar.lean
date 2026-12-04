module

public import RKCert.ReviewedNative.SDIRK8ThreeDonorDefectInterpolant

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
open DelayedRatio Opening Interpolation
variable {R : Type*} [CommRing R]

def B (v : R) := 1+2*v-v^2
def num (v h : R) :=
  B v*((v-2)*(4*v^2+v-2)+3*(v-1)*(v^2+3*v-2)*h-
    3*v*(v-2)*(2*v-1)*h^2+(v-2)*(v-1)^2*h^3)
def den (v h : R) :=
  (v-2)*B v*(4*v^2+v-2)+(v^5-6*v^4+8*v^3+8*v^2-3*v-2)*h
def first (v h : R) := 4*h-B v*(4-h)
def second (v h : R) := B v*((4-h)*(1+2*h-h^2)-4*h)
def nodal (v h : R) := h*(h-v)*(h-2*v)*(h+v-2)

/-- This integral identity is what detects a repeated fourth clock. -/
theorem scalar_identity (v h : R) :
    first v h*num v h+second v h*den v h=6*B v*(3*v-2)*nodal v h := by
  unfold first second num den nodal B
  ring

theorem at_clocks (v : R) :
    den v 0=(v-2)*B v*(4*v^2+v-2) ∧
    den v v=(v-1)*(v^5-9*v^4+14*v^3+16*v^2-6*v-4) ∧
    den v (2*v)=-(4*v-B v*(2-v))*(2*v^3-8*v^2+v+2) ∧
    den v (2-v)= -v^3*(v-2)*(v-1)^2 := by
  simp only [den,B]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

variable {K : Type*} [Field K]

theorem scale_U (g v h : K) : fourthU g (g*v) v (g*h)=4*g^7*v^2*num v h := by
  simp only [fourthU,U,constant,scale,linearCoef,quadraticCoef,rawBeta,feed,thirdNumerator,cubic,beta,num,B]
  ring

theorem scale_V (g v h : K) : fourthV g (g*v) v (g*h)=4*g^5*v^2*den v h := by
  simp only [fourthV,V,scale,linearCoef,quadraticCoef,rawBeta,feed,thirdNumerator,cubic,beta,den,B]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
