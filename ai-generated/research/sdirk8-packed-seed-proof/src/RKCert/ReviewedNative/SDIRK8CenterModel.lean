module

public import RKCert.ReviewedNative.SDIRK8CenterRank
public import RKCert.ReviewedNative.SDIRK8EndMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! Identify the three scalar polynomials with the actual reflected reads
of JF and JG minus the identity reads. Use the same six-column moment
calculus as the other end packets, not a second quadrature argument. -/
namespace RKResearch.Certified.SDIRK8WordPackets

variable {K : Type*} [Field K]

variable [CharZero K] {b x g : Fin 10 → K} {z : K}

set_option maxHeartbeats 3500000 in
/-- The four ordered model comparisons use only the supplied packet
moments. In particular the coefficient of the reversed defect is read
using symmetry, not a sign rule for the physical defect. -/
theorem PacketMoments.center_model (M : PacketMoments b x g z) (a : K) (i j : Bool) :
    read b (lift x g a i) (fun k => primitiveLift a j (x k)) -
      read b (lift x g a i) (lift x g a j) = centerGap z a i j := by
  have empty (u : Col K) : read b u 0 = 0 := dotProduct_zero _
  have rev (k n : ℕ) (h : n+k ≤ 5) :
      read b (defectCol x g k) (powerCol x n) = 0 :=
    (M.symm_read _ _).trans (M.single_read n k h)
  have p1 (n : ℕ) : read b (powerCol x 1) (powerCol x n) =
      z*read b (powerCol x 0) (powerCol x n) - read b (powerCol x 0) (powerCol x (n+1)) :=
    M.next_read 0 n
  have p2 (n : ℕ) : read b (powerCol x 2) (powerCol x n) =
      z*read b (powerCol x 1) (powerCol x n) - read b (powerCol x 1) (powerCol x (n+1)) :=
    M.next_read 1 n
  have p3 (n : ℕ) : read b (powerCol x 3) (powerCol x n) =
      z*read b (powerCol x 2) (powerCol x n) - read b (powerCol x 2) (powerCol x (n+1)) :=
    M.next_read 2 n
  change read b (lc x g a i).1 (lc x g a j).2 -
    read b (lc x g a i).1 (lc x g a j).1 = _
  have h := coordinates x g a
  cases i <;> cases j <;>
    simp (disch := decide) only [h.1, h.2, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, pc, ec, read_ladd, read_radd, read_lsmul, read_rsmul,
      M.single_read, rev, M.double_read, empty, p3, p2, p1, M.zero_read,
      mul_zero, add_zero, centerGap] <;>
    norm_num [gapFF, gapFG, gapGG] <;> ring

end RKResearch.Certified.SDIRK8WordPackets
