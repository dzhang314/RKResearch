module

public import RKCert.ReviewedNative.CubicCubicQuadraticReplay
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1TensorFactor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Integral coefficient coordinates for the exact center-one lift.
The inner quadratic is in u, the outer monic cubic in x=1470*a.
This module makes no numerical A01 assertion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open RKResearch.Certified.CubicCubicQuadraticReplay
open VerticalCenter1Model (centerOneCubic)

abbrev A01Opening := Q2 ℤ
abbrev A01Six := Q3 A01Opening

def a01OpeningCast (n : ℤ) : A01Opening := (n,0)
def a01OpeningAdd : A01Opening→A01Opening→A01Opening := a2 Int.add
def a01OpeningMul : A01Opening→A01Opening→A01Opening := m2 Int.add Int.mul (1,2)

def a01SixCast : ℤ→A01Six := c3 a01OpeningCast
def a01SixAdd : A01Six→A01Six→A01Six := a3 a01OpeningAdd

/-- The right hand side of x^3, in increasing x-degree and
in the opening basis (1,u). The scale is exactly 1470. -/
def a01SixReduction : A01Six :=
  ((1470^2*268,-1470^2*111),(-1470*1785,1470*735),(2880,-1080))

def a01SixMul : A01Six→A01Six→A01Six := m3 a01OpeningAdd a01OpeningMul a01SixReduction

variable {R S : Type*} [CommRing R] [CommRing S]

def a01OpeningRead (u : R) : A01Opening→R := v2 (fun n : ℤ=>(n:R)) u
def a01SixRead (x u : R) : A01Six→R := v3 (a01OpeningRead u) x

private theorem a01_opening_cast (u : R) (n : ℤ) : a01OpeningRead u (a01OpeningCast n)=n := by
  simp [a01OpeningRead,v2,a01OpeningCast]

private theorem a01_opening_add (u : R) (p q : A01Opening) :
    a01OpeningRead u (a01OpeningAdd p q)=a01OpeningRead u p+a01OpeningRead u q :=
  v2_a2 Int.cast_add u p q

private theorem a01_opening_mul (u : R) (clean : u^2=1+2*u) (p q : A01Opening) :
    a01OpeningRead u (a01OpeningMul p q)=a01OpeningRead u p*a01OpeningRead u q := by
  have read : u^2=v2 (fun n : ℤ=>(n:R)) u ((1,2):A01Opening) := by
    simp only [v2,Int.cast_one,Int.cast_ofNat]
    rw [clean]
    ring
  exact v2_m2 Int.cast_add Int.cast_mul read p q

theorem a01_six_read_cast (x u : R) (n : ℤ) :
    a01SixRead x u (a01SixCast n)=n := v3_c3 (a01_opening_cast u) x n

theorem a01_six_read_add (x u : R) (p q : A01Six) :
    a01SixRead x u (a01SixAdd p q)=a01SixRead x u p+a01SixRead x u q :=
  v3_a3 (a01_opening_add u) x p q

/-- Pure polynomial identity, even if 1470 is not a unit.
The factor 1470^2 multiplies the original nonmonic cubic. -/
theorem a01_scaled_cubic (a u : R) (cubic : centerOneCubic u a=0) :
    ((1470:R)*a)^3=a01SixRead ((1470:R)*a) u a01SixReduction := by
  simp only [a01SixRead,a01SixReduction,v3,a01OpeningRead,v2,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat]
  unfold centerOneCubic at cubic
  linear_combination (1470:R)^2*cubic

theorem a01_six_read_mul (a u : R) (clean : u^2=1+2*u)
    (cubic : centerOneCubic u a=0) (p q : A01Six) :
    a01SixRead ((1470:R)*a) u (a01SixMul p q)=
      a01SixRead ((1470:R)*a) u p*a01SixRead ((1470:R)*a) u q :=
  v3_m3 (a01_opening_add u) (a01_opening_mul u clean) (a01_scaled_cubic a u cubic) p q

theorem a01_six_read_map (f : R→+*S) (x u : R) (p : A01Six) :
    f (a01SixRead x u p)=a01SixRead (f x) (f u) p := by
  simp only [a01SixRead,a01OpeningRead,v3,v2,map_add,map_mul,map_pow,map_intCast]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
