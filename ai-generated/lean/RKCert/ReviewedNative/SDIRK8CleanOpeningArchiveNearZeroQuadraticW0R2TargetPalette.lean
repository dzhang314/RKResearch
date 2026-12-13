module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Denominators only for the original W=0 r2 branch. Its
constant row is zero; the remaining exact indices are 1..29,
using the already checked powers-of-13 palette. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R2DenIndex : Fin 29→Fin 4→Fin 29 :=
  ![![0,0,0,0],![1,1,0,1],![1,2,2,2],![3,3,3,3],![4,4,4,4],
    ![5,5,5,5],![6,6,6,6],![7,7,7,7],![8,8,8,8],![9,9,9,9],
    ![10,10,10,10],![11,11,11,11],![12,12,12,12],![13,12,13,13],![14,14,14,14],
    ![15,15,15,15],![16,16,16,16],![17,16,17,17],![18,18,18,18],![19,18,19,19],
    ![20,20,20,20],![21,21,21,21],![22,21,21,22],![23,23,23,23],![24,24,24,24],
    ![25,25,24,25],![26,26,26,26],![27,27,27,27],![28,28,28,28]]

def quadraticW0R2DenExponent (i : Fin 29) (k : Fin 4) : ℕ :=
  (quadraticW0R2DenIndex i k).val+1

theorem quadratic_w0_r2_original_zero (k : Fin 4) :
    quadraticStrippedCentreQ 2 0 k=(0,1) := by
  fin_cases k <;> rfl

theorem quadratic_w0_r2_den_palette_read (i : Fin 29) (k : Fin 4) :
    (quadraticStrippedCentreQ 2 i.succ k).2=
      quadraticW0R0DenPalette (quadraticW0R2DenIndex i k).castSucc := by
  fin_cases i <;> fin_cases k <;> rfl

theorem quadratic_w0_r2_den_power (i : Fin 29) (k : Fin 4) :
    (quadraticStrippedCentreQ 2 i.succ k).2=(13:ℕ)^(quadraticW0R2DenExponent i k) :=
  (quadratic_w0_r2_den_palette_read i k).trans
    (quadratic_w0_r0_den_palette_power (quadraticW0R2DenIndex i k).castSucc)

theorem quadratic_w0_r2_den_exponent_le (i : Fin 29) (k : Fin 4) :
    quadraticW0R2DenExponent i k≤29 :=
  Nat.succ_le_of_lt (quadraticW0R2DenIndex i k).isLt

def quadraticW0R2SmallDen : ℕ := 13^29

def quadraticW0R2OuterScale : ℕ := 8*4^14*13^223

private theorem quadratic_w0_r2_factor_symbolic (s : ℕ) :
    (8*4^14*s^223)*s^29=8*(4*s^18)^14 := by
  calc
    _=(8*4^14)*(s^223*s^29) := by rw [Nat.mul_assoc]
    _=(8*(4^14*s^(18*14))) := by simp only [←pow_add,Nat.mul_assoc]
    _=_ := by rw [mul_pow,pow_mul]

theorem quadratic_w0_r2_outer_scale_split :
    quadraticW0R2OuterScale*quadraticW0R2SmallDen=8*quadraticW0Den^14 :=
  quadratic_w0_r2_factor_symbolic 13

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
