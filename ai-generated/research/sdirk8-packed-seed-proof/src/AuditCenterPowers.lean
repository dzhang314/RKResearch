module

public import AuditCenterPivot
public import AuditQuadraticFitMJoin
import all AuditSDIRK8CenteredMomentSemantic
import all AuditCubicReadoutsJoin
import Mathlib.Tactic.Ring

public section

/-! Read the same centered square, pair and signed triple in two ways.
The high powers of W never need fresh polynomial residues. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterRank

open IntegerPolyRootReplay
open IntegerPolyRootReplay.Packing (read)
open CubicCoeffGate (z a sq v read_v read_a read_z read_const read_sq D_read)
open QuadraticFit (S0 S1 S2 sqM pairM triM read_S0 read_S1 read_S2)
open IntegerGuard (D)

variable {K : Type*} [CommRing K] {y : K}
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem read_W (y : K) : read y W = 2*read y m - read y z := by
  simp only [W, Packing.read, Int.cast_ofNat]

theorem center_read (y : K) : read y W = CenteredF.headCenter y 4 := by
  rw [read_W, read_z]
  rfl

private theorem sq_read (root : eval P y = 0) : read y sqM = (read y W)^2 := by
  rw [sqM, read_v, center_read]
  exact CenteredF.eval_mSquare root

private theorem pair_read (root : eval P y = 0) :
    read y pairM = (read y S0-read y sqM)*(read y S1-read y sqM) := by
  simp only [pairM, sqM, read_v, read_S0, read_S1, PrimitiveMArm.eval_pair root,
    PrimitiveMArm.fixed_read]

private theorem tri_read (root : eval P y = 0) :
    read y triM = read y pairM*(read y S2-read y sqM) := by
  simp only [triM, pairM, sqM, read_v, read_S2, PrimitiveMArm.eval_triple root,
    PrimitiveMArm.fixed_read]

theorem s2_read (root : eval P y = 0) : read y s2 = (read y W)^4 := by
  simp only [s2, Packing.read, pair_read root, sq_read root]
  ring

theorem s3_read (root : eval P y = 0) : read y s3 = (read y W)^6 := by
  simp only [s3, Packing.read, tri_read root, pair_read root, s2_read root, sq_read root]
  ring

theorem mHw_read (root : eval P y = 0) :
    read y MHw = 4*read y W*(read y m-read y a)*
      (18*(D : K)^2-15*(D : K)*read y m+2*(read y m)^2) := by
  simp only [MHw, mw, m2w, m3w, Packing.read, read_const, s2_read root, sq_read root,
    read_W, Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, D_read]
  ring

theorem fw_read (root : eval P y = 0) :
    read y Fw = 4*read y W*(-108*(D : K)^3+198*(D : K)^2*read y m-
      57*(D : K)*(read y m)^2+4*(read y m)^3) := by
  simp only [Fw, mw, m2w, m3w, Packing.read, s2_read root, sq_read root,
    read_W, Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, D_read]
  ring

private theorem sq_a (root : eval P y = 0) : read y sq = (read y Wa)^2 := by
  simp only [Wa, Packing.read, Int.cast_ofNat, read_sq root, read_a, read_z]

private theorem even_odd (root : eval P y = 0) :
    read y even + read y W*read y odd =
      ((read y W+read y k)*((read y W+read y k)^2-36*(D : K)^2))^2 := by
  simp only [even, odd, h0, h1, h2, h3, h4, h5, kk, Packing.read, read_const,
    s3_read root, s2_read root, sq_read root, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, D_read]
  ring

private theorem shifted (root : eval P y = 0) :
    read y so = (read y W)^2*read y odd := by
  simp only [so, odd, Packing.read, s3_read root, s2_read root, sq_read root]
  ring

private theorem t2_scalar (w a e o : K) :
    81*((w^2+a^2)*(e+w*o)-2*a*(w*e+w^2*o)) = 81*(w-a)^2*(e+w*o) := by ring

private theorem t2_restore (t a z D : K) :
    81*(2*t-z-(2*a-z))^2*
        (((2*t-z)+(z-8*D))*(((2*t-z)+(z-8*D))^2-36*D^2))^2 =
    256*(9*(t-a)*(t-D)*(t-4*D)*(t-7*D))^2 := by ring

theorem t2_read (root : eval P y = 0) :
    read y t2 = 256*(9*(read y m-read y a)*(read y m-(D : K))*
      (read y m-4*(D : K))*(read y m-7*(D : K)))^2 := by
  simp only [t2, Packing.read, Int.cast_ofNat, sq_read root, sq_a root, shifted root]
  rw [t2_scalar, even_odd root]
  simp only [Wa, k, Packing.read, read_const, read_W, Int.cast_ofNat, Int.cast_mul, D_read]
  exact t2_restore _ _ _ _

theorem cc_read (root : eval P y = 0) : read y cc = 4*read y C := by
  simp only [cc, C, Packing.read, CubicCoeffGate.read_b4 root,
    Int.cast_ofNat, Int.cast_pow, read_a]
  ring

#print axioms mHw_read
#print axioms fw_read
#print axioms t2_read
#print axioms cc_read
end RKResearch.Certified.SDIRK8ACWordWitness.CenterRank
