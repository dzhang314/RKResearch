module

public import RKCert.ReviewedNative.SDIRK8BlindBilateralCharges
public import RKCert.ReviewedNative.FiveCardinalBothDonors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open FiveCardinal MomentWindow
variable {K : Type*} [Field K]

def Xrear (g y : K) := (1-g-y)/g
def Zrear (g y : K) := 3*(Xrear g y)/2
def donorU (g x t : K) := absU g x (zThree g x) (1-g-g*t)

structure ProductFile (K : Type*) where
  r5 : K
  r4 : K
  e5 : K
  e4 : K
  ratio : Site→K
  ratioInv : Site→K
  denInv : Site→K

def fixedScale (L : ProductFile K) (g x y : K) (i : Site) :=
  donorU g x (label (Xrear g y) (Zrear g y) i)*L.ratioInv i

def rawCheck (L : ProductFile K) (g x y t : K) :=
  residual (Wread g x) (VR g x) (Ksquare g x 0) (Ksquare g x 1) (Xrear g y) (Zrear g y) t (2-t)
    (L.ratio .first) (donorU g x t) (fixedScale L g x y) L.denInv

/-- A scalar file is meaningful at a true point, not evidence of a
tableau. This interface includes the arithmetic needed before any
physical stage or cardinal cancellation. -/
structure FileValid (L : ProductFile K) (g x y : K) : Prop where
  xlive : Xrear g y≠0
  zlive : Zrear g y≠0
  separate : Xrear g y≠Zrear g y
  r5live : L.r5≠0
  r4live : L.r4≠0
  r0 : Yr0 g x=L.r5+L.r4
  r1 : Yr1 g x=Xrear g y*L.r5+Zrear g y*L.r4
  c0 : Cread g x 0=L.e5+L.e4
  c1 : Cread g x 1=Xrear g y*L.e5+Zrear g y*L.e4
  first : L.ratio .first*L.r5=L.e5
  second : L.ratio .second*L.r4=L.e4
  units : ∀ i,L.ratio i*L.ratioInv i=1
  denominators : ∀ i,L.denInv i*Fi (Xrear g y) (Zrear g y) i (label (Xrear g y) (Zrear g y) i)=1
  origin : ∀ t,fixedRead (VR g x) (Xrear g y) (Zrear g y) t (2-t) .zero+
    lambda (Wread g x) (VR g x) (Xrear g y) (Zrear g y) t (2-t) (L.ratio .first)=
      L.ratio .zero*fixedRead (Wread g x) (Xrear g y) (Zrear g y) t (2-t) .zero

theorem pair_unique {X Z a b c d : K} (ne : X≠Z) (s : a+b=c+d) (h : X*a+Z*b=X*c+Z*d) :
    a=c ∧ b=d := by
  have e : (X-Z)*(a-c)=0:=by linear_combination h-Z*s
  have ac:=sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne))
  exact ⟨ac,add_left_cancel (ac ▸ s)⟩

theorem ratio_of_charge {r e m n k : K} (live : r≠0) (scale : k*r=e) (trueMass : r*n=e*m) :
    n=k*m := by
  apply mul_left_cancel₀ live
  rw [←scale] at trueMass
  linear_combination trueMass

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
