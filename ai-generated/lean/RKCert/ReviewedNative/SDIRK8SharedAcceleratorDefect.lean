module

public import RKCert.ReviewedNative.SDIRK8FourthPrimitivePath
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator

open DelayedRatio Opening CausalFour
open scoped Matrix

variable {R : Type*} [Field R]

/-- This is the ordinary or signed accelerator evaluation after removing
its common diagonal and source-weight factors. The clock is shifted and
divided by the common diagonal. The defect is the corresponding D2. -/
def head (u h z : R) := feed u*(1+2*h-h^2-z)+2*slope u*h*(h-u)

/-- The similarly normalized strict action, scaled by another factor
6 beta. This definition does not divide by any value. -/
def action (u h z : R) := (slope u-2*feed u)*(Primitive.first u h*z+Primitive.second u h)+
  3*beta u*slope u*(h-2*u)*(z-1-2*h+h^2)

/-- Two fixed-clock readings split over exactly the three opening nodes.
No additional pole or clock factor occurs in this determinant. -/
theorem fixed_clock_determinant (u h z w : R) :
    head u h z*action u h w-head u h w*action u h z=
      (-4)*u^3*(u-2)*(u-1)^2*h*(h-u)*(h-2*u)*(w-z) := by
  unfold head action slope feed beta Primitive.first Primitive.second Primitive.B
  ring

variable {K I : Type*} [Field K]
variable {M : (I→K)→ₗ[K](I→K)} {h w : I→K} {g t u : K}

/-- Derive both affine readings from the genuine opening laws. The
source weight is not inverted, including in the signed orientation. -/
theorem physical_readings (o : Frame.OpeningLaws M h w g t) (i : I)
    (ng : g≠0) {x z : K} (ht : t=g*u) (hx : h i=g*x)
    (hz : rawDefect M h w g i=g^2*w i*z) :
    2*rawHead M h w g t i=g^5*w i*head u x z ∧
    12*beta u*M (rawHead M h w g t) i=g^6*w i*action u x z := by
  have ff : rawFeed g t=g^3*feed u := by rw [ht]; unfold rawFeed rawBeta feed beta; ring
  have ss : rawSlope g t=g^3*slope u := by rw [ht]; unfold rawSlope slope; ring
  let Y := M (M w)
  let V := M (h*(h*w))
  let T := M (M (M w))
  have seed : M w i=h i*w i := congrFun o.seed i
  have yr : rawDefect M h w g i=(g^2+2*g*h i-(h i)^2)*w i+2*Y i := raw_at g h w i
  rw [hz,hx] at yr
  have cub : 2*V i=T i+h i*Y i := congrFun o.cube i
  rw [hx] at cub
  have tr := cubic_trace o i
  dsimp only at tr
  rw [ht,hx] at tr
  have paid := Primitive.primitive_trace g u x (rawDefect M h w g i) (w i) (T i) ng tr
  change 6*Primitive.B u*T i=g*Primitive.first u x*rawDefect M h w g i+
    g^3*Primitive.second u x*w i at paid
  rw [show Primitive.B u=beta u from rfl,hz] at paid
  have eqh : (h-t • (1:I→K))*M w=h*(h*w)-t • (M w) := by
    funext j
    change (h j-t*1)*M w j=h j*(h j*w j)-t*M w j
    rw [o.seed,Pi.mul_apply]
    ring
  have readH : rawHead M h w g t i=g^3*(slope u*((h i-t)*(h i*w i))-feed u*Y i) := by
    change rawSlope g t*((h i-t*1)*M w i)-rawFeed g t*Y i=_
    rw [ss,ff,seed]
    ring
  have readA : M (rawHead M h w g t) i=g^3*(slope u*(V i-t*Y i)-feed u*T i) := by
    simp only [rawHead,map_sub,map_smul,eqh]
    change rawSlope g t*(V i-t*Y i)-rawFeed g t*T i=_
    rw [ss,ff]
    ring
  constructor
  · rw [readH,hx,ht]
    unfold head
    linear_combination (g^3*feed u)*yr
  · rw [readA,ht]
    unfold action
    linear_combination 6*beta u*g^3*slope u*cub+g^3*(slope u-2*feed u)*paid-
      3*beta u*g^4*slope u*(x-2*u)*yr

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
