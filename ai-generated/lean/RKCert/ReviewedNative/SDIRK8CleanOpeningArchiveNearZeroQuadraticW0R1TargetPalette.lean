module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetPalette
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Index-only denominator read for the original W=0 residual
one. Reuse the paid 13 palette and the existing small denominator.
No literal numerator or determinant is duplicated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R1DenIndex : Fin 29→Fin 4→Fin 29 :=
  ![![0,0,0,0],![1,1,1,1],![2,2,2,1],![3,3,2,3],![4,4,4,4],
    ![5,5,5,5],![5,6,6,6],![7,7,7,7],![8,7,8,8],![9,9,9,9],
    ![10,10,10,10],![11,11,11,11],![12,10,12,12],![13,13,13,13],![14,14,14,13],
    ![15,15,15,15],![16,16,16,16],![17,17,17,17],![18,18,18,18],![19,19,19,19],
    ![19,20,20,20],![21,21,20,21],![21,22,22,22],![23,23,23,23],![24,24,24,24],
    ![25,25,25,25],![26,26,26,26],![26,27,27,27],![28,28,28,28]]

def quadraticW0R1DenExponent (i : Fin 29) (k : Fin 4) : ℕ :=
  (quadraticW0R1DenIndex i k).val+1

theorem quadratic_w0_r1_original_zero (k : Fin 4) :
    quadraticStrippedCentreQ 1 0 k=(0,1) := by
  fin_cases k <;> rfl

theorem quadratic_w0_r1_den_palette_read (i : Fin 29) (k : Fin 4) :
    (quadraticStrippedCentreQ 1 i.succ k).2=
      quadraticW0R0DenPalette (quadraticW0R1DenIndex i k).castSucc := by
  fin_cases i <;> fin_cases k <;> rfl

theorem quadratic_w0_r1_den_power (i : Fin 29) (k : Fin 4) :
    (quadraticStrippedCentreQ 1 i.succ k).2=(13:ℕ)^(quadraticW0R1DenExponent i k) :=
  (quadratic_w0_r1_den_palette_read i k).trans
    (quadratic_w0_r0_den_palette_power (quadraticW0R1DenIndex i k).castSucc)

theorem quadratic_w0_r1_den_exponent_le (i : Fin 29) (k : Fin 4) :
    quadraticW0R1DenExponent i k≤29 :=
  Nat.succ_le_of_lt (quadraticW0R1DenIndex i k).isLt

def quadraticW0R1SmallDen : ℕ := quadraticW0R2SmallDen

def quadraticW0R1OuterScale : ℕ := 26*quadraticW0R0OuterScale

theorem quadratic_w0_r1_common_den_down :
    quadraticW0R0SmallDen=13*quadraticW0R1SmallDen :=
  pow_succ' (13:ℕ) 29

private theorem r1_outer_assoc (s l : ℕ) : (26*s)*l=2*(s*(13*l)) := by
  rw [show (26:ℕ)=2*13 from rfl]
  ac_rfl

theorem quadratic_w0_r1_outer_scale_split :
    quadraticW0R1OuterScale*quadraticW0R1SmallDen=16*quadraticW0Den^13 := by
  calc
    _=2*(quadraticW0R0OuterScale*(13*quadraticW0R1SmallDen)) := r1_outer_assoc _ _
    _=2*(quadraticW0R0OuterScale*quadraticW0R0SmallDen) := by rw [quadratic_w0_r1_common_den_down]
    _=2*(8*quadraticW0Den^13) := congrArg (fun n : ℕ=>2*n) quadratic_w0_r0_outer_scale_split
    _=(2*8)*quadraticW0Den^13 := (Nat.mul_assoc 2 8 _).symm
    _=_ := rfl

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
