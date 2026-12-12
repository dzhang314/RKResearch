module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentCofactors
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Exact small linear kernel certificate for the six upper
entries of the projected center-zero bivector. The signed
coefficients are the wedges of the three literal moment columns.
No numerical model, choice of pivot, or third-jet arithmetic. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

/-- Input order 01,02,03,12,13,23; output moment order ab,ac,bc. -/
def zeroMomentProjectUpper (x : Fin 6→R) : Segre.Col R :=
  ⟨-564480*x 0-188160*x 1-40320*x 2-18816*x 3-5376*x 4-448*x 5,
    -188160*x 0-59136*x 1-12096*x 2-5376*x 3-1456*x 4-112*x 5,
    -18816*x 0-5376*x 1-1008*x 2-448*x 3-112*x 4-8*x 5⟩

/-- The remaining six upper data are those of P wedge q,
P=(1,-18,126,-336), q=(0,x₀,x₁,x₂). Only the constant 896
is cancelled, not a clock or a Plücker pivot. -/
theorem zero_moment_upper_kernel [IsDomain R] (x : Fin 6→R)
    (live : (896:R)≠0) (zero : zeroMomentProjectUpper x=⟨0,0,0⟩) :
    x 3= -18*x 1-126*x 0 ∧
    x 4= -18*x 2+336*x 0 ∧
    x 5=126*x 2+336*x 1 := by
  have e₀:=congrArg Segre.Col.a zero
  have e₁:=congrArg Segre.Col.b zero
  have e₂:=congrArg Segre.Col.c zero
  dsimp only [zeroMomentProjectUpper] at e₀ e₁ e₂
  have k₀ : (896:R)*(x 3-(-18*x 1-126*x 0))=0 := by
    linear_combination -e₀+8*e₁-56*e₂
  have k₁ : (896:R)*(x 4-(-18*x 2+336*x 0))=0 := by
    linear_combination 8*e₀-56*e₁+336*e₂
  have k₂ : (896:R)*(x 5-(126*x 2+336*x 1))=0 := by
    linear_combination -56*e₀+336*e₁-1680*e₂
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp k₀).resolve_left live),
    sub_eq_zero.mp ((mul_eq_zero.mp k₁).resolve_left live),
    sub_eq_zero.mp ((mul_eq_zero.mp k₂).resolve_left live)⟩

/-- The calibrated signed moment read has determinant -a².
The three explicit equations avoid a determinant expansion. -/
theorem zero_moment_calibration_injective_at_zero [IsDomain R] (a : R) (q : Segre.Col R)
    (live : a≠0) (zero : zeroMomentCalibrate a q=⟨0,0,0⟩) : q=⟨0,0,0⟩ := by
  have e₀:=congrArg Segre.Col.a zero
  have e₁:=congrArg Segre.Col.b zero
  have e₂:=congrArg Segre.Col.c zero
  change a^2*q.a+(-a)*q.b+1*q.c=0 at e₀
  change (-2*a)*q.a+1*q.b+0*q.c=0 at e₁
  change (-2*a)*q.a+(1+4*a)*q.b+(-7)*q.c=0 at e₂
  have b : q.b=2*a*q.a := by linear_combination e₁
  have c : q.c=a^2*q.a := by linear_combination e₀+a*e₁
  have d : a^2*q.a=0 := by
    rw [b,c] at e₂
    linear_combination e₂
  have za : q.a=0 := (mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 live)
  have zb : q.b=0 := by rw [b,za,mul_zero]
  have zc : q.c=0 := by rw [c,za,mul_zero]
  rcases q with ⟨q₀,q₁,q₂⟩
  change q₀=0 at za
  change q₁=0 at zb
  change q₂=0 at zc
  rw [za,zb,zc]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
