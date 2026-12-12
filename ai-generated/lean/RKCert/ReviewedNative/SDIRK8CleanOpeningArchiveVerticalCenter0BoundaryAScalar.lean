module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentEulerBoundary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The negative right-column first polar after the projected
front kernel K has the form P wedge q. This is a signed moment
identity, independent of any residue model or numerical data. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut IntegralWord ArchiveQ0
open ArchiveQ0.ExteriorPencil

variable {R : Type*} [CommRing R]

def zeroBoundaryTneg (a : R) (p : Vectors R) : R :=
  dotFour p (fun i=>(mass (i.val+1):R)-a*(mass i.val:R))

def zeroBoundaryT3 (a : R) (p : Vectors R) : R :=
  dotFour p (fun i=>(mass (i.val+5):R)-a*(mass (i.val+4):R))

def zeroBoundaryFirstPolar (a : R) (p q : Vectors R) : R :=
  zeroBoundaryTneg a p*zeroBoundaryT3 a q-zeroBoundaryTneg a q*zeroBoundaryT3 a p

def zeroBoundaryARead (a x y z : R) : R :=
  2016*(200*a-20)*((56-336*a)*x+(8-56*a)*y+(1-8*a)*z)

/-- The exact oriented pair is (-1,3), with P first: the second
term of its alternating product vanishes because T₃(P)=0. -/
theorem zero_boundary_first_polar_kernel_read (a x y z : R) :
    zeroBoundaryFirstPolar a (![1,-18,126,-336] : Vectors R) ![0,x,y,z]=
      zeroBoundaryARead a x y z := by
  norm_num [zeroBoundaryFirstPolar,zeroBoundaryTneg,zeroBoundaryT3,zeroBoundaryARead,
    dotFour,mass,Nat.factorial]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
