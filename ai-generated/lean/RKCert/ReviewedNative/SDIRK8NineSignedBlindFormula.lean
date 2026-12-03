module

public import RKCert.ReviewedNative.SDIRK8NineSignedBlindSeven
public import RKCert.ReviewedNative.SDIRK8NineMissingShortDiagonals
import Mathlib.Tactic.Ring

@[expose] public section

/-! Transfer the seven literal factors to the unlocalized integer read.
Only the common SDIRK diagonal is cancelled here. -/
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead IntegerPolyRootReplay
variable {K : Type*} [Field K]

def baseRead (g t u : K) (j : ℕ) :=
  ScaledNodalQuadrature.read 1 (fun k=>(ScaledNodalQuadrature.weight k:K)) (five g t u) j

def hom (g t y a d s : K) := (1+2*y-y^2)*(d^2*baseRead g t (g*y) 2-
  d*(3*s-a*d)*baseRead g t (g*y) 1+s*(2*s-a*d)*baseRead g t (g*y) 0)

theorem homogeneous_paid (g t y a d s m : K) (ng : g≠0) (middle : s=m*d)
    (original : beta g (g*y)*read7 g t (g*y) a m=0) : hom g t y a d s=0 := by
  have factors : read7 g t (g*y) a m=baseRead g t (g*y) 2-(3*m-a)*baseRead g t (g*y) 1+
      m*(2*m-a)*baseRead g t (g*y) 0:=by
    simp only [read7,seven,ScaledNodalQuadrature.read,one_mul,baseRead]
    ring
  have z : g^2*(hom g t y a d s)=0:=by
    calc
      _=d^2*(beta g (g*y)*read7 g t (g*y) a m):=by
        rw [middle,factors]
        unfold hom beta
        ring
      _=0:=by rw [original,mul_zero]
  exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ ng)

def seqRead (g y : K) (p : Seq) := hor10 y (values g p)

end RKResearch.Certified.Graded.DepthNine.SignedNodal
