module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0BoundaryAScalar
public import RKCert.ReviewedNative.PolynomialRankOneConstantColumns
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Compact moment reads for the projected third-head stencil.
Indices are shifted by one so that literal index 0 is the
negative right column, not the ordinary column 0. The signed
combination only needs three moments of the second vector. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut IntegralWord ArchiveQ0
open ArchiveQ0.ExteriorPencil
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def shiftedRightMoment (p : Vectors R) (j : ℕ) : R :=
  dotFour p (fun i=>(mass (i.val+j):R))

def shiftedRightT (a : R) (p : Vectors R) (j : ℕ) : R :=
  shiftedRightMoment p (j+1)-a*shiftedRightMoment p j

def shiftedRightL (p : Vectors R) (j : ℕ) : R :=
  shiftedRightMoment p j-(j:R)*shiftedRightMoment p (j+1)

def rightMomentBracket (m n : Vectors R→ℕ→R) (p q : Vectors R) (j k : ℕ) : R :=
  m p j*n q k-m q j*n p k

/-- Shifted index 0 acts as ordinary -1. This extends the
oriented two-column moment formula, not the physical deck. -/
def shiftedRightPolar (a : R) (p q : Vectors R) (j k : ℕ) : Segre.Col R :=
  ⟨rightMomentBracket (shiftedRightT a) (shiftedRightT a) p q j k,
    rightMomentBracket shiftedRightMoment (shiftedRightT a) p q j k+
      rightMomentBracket (shiftedRightT a) shiftedRightMoment p q j k,
    rightMomentBracket shiftedRightL (shiftedRightT a) p q j k+
      rightMomentBracket (shiftedRightT a) shiftedRightL p q j k⟩

def projectedMomentFixed : Vectors R := ![1,-18,126,-336]

private theorem fixed_right_moments :
    shiftedRightMoment (projectedMomentFixed : Vectors R) 0=-403200 ∧
    shiftedRightMoment (projectedMomentFixed : Vectors R) 1=-40320 ∧
    shiftedRightMoment (projectedMomentFixed : Vectors R) 2=-2016 ∧
    shiftedRightMoment (projectedMomentFixed : Vectors R) 3=0 ∧
    shiftedRightMoment (projectedMomentFixed : Vectors R) 4=0 ∧
    shiftedRightMoment (projectedMomentFixed : Vectors R) 5=0 := by
  norm_num [shiftedRightMoment,projectedMomentFixed,dotFour,mass,Nat.factorial]

/-- Linear read of the high right vector (T,M,L) against the
three lower moments of the fixed vector. -/
def projectedMomentPair (v : Segre.Col R) (t m l : R) : Segre.Col R :=
  ⟨t*v.a,m*v.a+t*v.b,l*v.a+t*v.c⟩

def upperMomentTwo (a x y : R) : Segre.Col R := ⟨y-a*x,x,x-3*y⟩
def upperMomentThree (a y z : R) : Segre.Col R := ⟨z-a*y,y,y-4*z⟩

/-- First column of the compact scalar determinant: (1,3)
in actual indices, hence (2,4) in the shifted model. -/
theorem projected_first_polar_three_moments (a : R) (q : Vectors R) :
    let y:=shiftedRightMoment q 4
    let z:=shiftedRightMoment q 5
    shiftedRightPolar a projectedMomentFixed q 2 4=
      scale 2016 (projectedMomentPair (upperMomentThree a y z) a (-1) (-1)) := by
  obtain ⟨_,_,m₁,m₂,m₃,m₄⟩:=fixed_right_moments (R:=R)
  simp only [shiftedRightPolar,rightMomentBracket,shiftedRightT,shiftedRightL,
    Nat.reduceAdd,m₁,m₂,m₃,m₄,projectedMomentPair,upperMomentThree,scale]
  congr 1 <;> norm_num <;> ring

/-- Second column of the compact scalar determinant. The last
term is genuinely the negative column (shifted index 0). -/
theorem projected_third_deviation_three_moments (a : R) (q : Vectors R) :
    let x:=shiftedRightMoment q 3
    let y:=shiftedRightMoment q 4
    let z:=shiftedRightMoment q 5
    let Y:=shiftedRightPolar a (projectedMomentFixed : Vectors R) q
    add (scale 9 (add (Y 1 4) (scale (-1) (Y 2 3))))
      (scale (2*a) (add (Y 1 3) (scale (-1) (Y 0 4))))=
      scale 2016 (add
        (projectedMomentPair (upperMomentThree a y z) (-400*a^2+220*a-9) (400*a-180) (400*a-171))
        (projectedMomentPair (upperMomentTwo a x y) (40*a^2-11*a) (9-40*a) (9-38*a))) := by
  obtain ⟨mN,m₀,m₁,m₂,m₃,m₄⟩:=fixed_right_moments (R:=R)
  simp only [shiftedRightPolar,rightMomentBracket,shiftedRightT,shiftedRightL,Nat.reduceAdd,
    mN,m₀,m₁,m₂,m₃,m₄,projectedMomentPair,upperMomentThree,upperMomentTwo,scale,add]
  congr 1 <;> norm_num <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
