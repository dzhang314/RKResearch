module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact common denominator for row 0 of the original W=0
stripped data. There are only 30 distinct literal denominators.
No determinant, packed equality, or high integer power is evaluated here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R0DenPalette : Fin 30→ℕ :=
  ![0xd,0xa9,0x895,0x6f91,0x5aa5d,
    0x49a6b9,0x3bd7765,0x309f1021,0x27813d1ad,0x201901a5c9,
    0x1a145156b35,0x1530821671b1,0x113769b23c5fd,0xdfd05e0d10dd9,0xb5d94c6a9db405,
    0x93c08e16a022441,0x780c7372621bd74d,0x618a1dccefb69eee9,0x4f40383682c46121d5,0x40642dac4a3f8eeb7d1,
    0x3451651bfc53a41f559d,0x2a822226bd03f559758f9,0x2289bbbf79933758af84a5,0x1c0fe88b92c79cf80e9bc61,0x16ccecf167422f898bde90ed,
    0x1286808423e5c69fc1a4d5c09,0xf0d486b5d2ab161cd55edac75,0xc3acad73bb2b01f76d5d11c1f1,0x9efc4cee0812f19908db9e6d93d,0x812cfe81668f644c573270b90819]

def quadraticW0R0DenIndex : Fin 30→Fin 4→Fin 30 :=
  ![![0,0,0,0],![1,1,1,0],![2,2,2,2],![3,3,3,3],![4,4,4,4],
    ![5,5,5,5],![6,6,6,6],![7,7,7,6],![8,8,8,8],![9,9,9,9],
    ![10,10,10,10],![10,11,11,11],![12,12,12,12],![13,13,13,13],![14,14,14,14],
    ![14,15,15,15],![16,16,16,16],![17,17,17,17],![18,18,18,18],![19,19,19,19],
    ![20,20,20,20],![21,21,21,21],![22,22,21,22],![23,23,23,23],![24,24,24,24],
    ![25,25,25,25],![25,26,26,26],![27,27,27,27],![28,28,28,28],![29,29,29,29]]

def quadraticW0R0DenExponent (j : Fin 30) (k : Fin 4) : ℕ :=
  (quadraticW0R0DenIndex j k).val+1

theorem quadratic_w0_r0_den_palette_read (j : Fin 30) (k : Fin 4) :
    (quadraticStrippedCentreQ 0 j k).2=quadraticW0R0DenPalette (quadraticW0R0DenIndex j k) := by
  fin_cases j <;> fin_cases k <;> rfl

theorem quadratic_w0_r0_den_palette_power (i : Fin 30) :
    quadraticW0R0DenPalette i=(13:ℕ)^(i.val+1) := by
  fin_cases i <;> decide

theorem quadratic_w0_r0_den_power (j : Fin 30) (k : Fin 4) :
    (quadraticStrippedCentreQ 0 j k).2=(13:ℕ)^(quadraticW0R0DenExponent j k) :=
  (quadratic_w0_r0_den_palette_read j k).trans
    (quadratic_w0_r0_den_palette_power (quadraticW0R0DenIndex j k))

theorem quadratic_w0_r0_den_exponent_le (j : Fin 30) (k : Fin 4) :
    quadraticW0R0DenExponent j k≤30 :=
  Nat.succ_le_of_lt (quadraticW0R0DenIndex j k).isLt

def quadraticW0R0SmallDen : ℕ := 13^30
def quadraticW0R0OuterScale : ℕ := 8*4^13*13^204

private theorem quadratic_w0_r0_factor_symbolic (s : ℕ) :
    (8*4^13*s^204)*s^30=8*(4*s^18)^13 := by
  calc
    _=(8*4^13)*(s^204*s^30) := by rw [Nat.mul_assoc]
    _=8*(4^13*s^(18*13)) := by simp only [←pow_add,Nat.mul_assoc]
    _=8*(4*s^18)^13 := by rw [mul_pow,pow_mul]

theorem quadratic_w0_r0_outer_scale_split :
    quadraticW0R0OuterScale*quadraticW0R0SmallDen=8*quadraticW0Den^13 :=
  quadratic_w0_r0_factor_symbolic 13

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
