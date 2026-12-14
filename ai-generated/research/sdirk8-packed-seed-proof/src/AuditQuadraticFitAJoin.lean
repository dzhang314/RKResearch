module

public import AuditQuadraticFitA
public import AuditMovingCubicJoin
public import AuditSDIRK8PrimitiveAPairChain
import all AuditCubicReadoutsJoin
import all AuditSDIRK8CondensedCubic
import all AuditSDIRK8DecoderPivot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first moving row of the quadratic fit. No interpolation by
division: the primitive square and pair suffice to evaluate the monic
products, and the two moving factors are reduced by the cubic identities. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit

open IntegerPolyRootReplay
open IntegerPolyRootReplay.Packing (read Expr)
open IntegerPolyRootReplay.RationalResidue (qEval denominator_ne_zero)
open IntegerPolyRootReplay.ScaledResidueChain (Value)
open CubicCoeffGate (d sq read_v read_sq read_z read_a read_const read_b4 ell_read D_scale D_read)
open ConstructorInternal (clocks vecAt factorHeads)
open CenteredF (headCenter)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

section
variable {K : Type*} [CommRing K]

def t (y s : K) : K :=
  read y c0 * ((s-read y S1)*(s-read y S2)) +
  read y c1 * ((s-read y S0)*(s-read y S2)) +
  read y c2 * ((s-read y S0)*(s-read y S1))

def J (y : K) : K := 2*156^2*(d : K)^5*read y G

private theorem read_fixed (y : K) (k : Nat) (j : Int)
    (h : CenterAProduct.fixedCenter k = scale d [j,-1]) :
    read y (.coeff (d^2) (.times (.atom [j,-1]) (.atom [j,-1]))) =
      (eval (CenterAProduct.fixedCenter k) y)^2 := by
  rw [h, eval_scale, mul_pow]
  simp only [Packing.read, Int.cast_mul, pow_two]

theorem read_S0 (y : K) : read y S0 = (eval (CenterAProduct.fixedCenter 1) y)^2 :=
  read_fixed y 1 26 (by decide +kernel)

theorem read_S1 (y : K) : read y S1 = (eval (CenterAProduct.fixedCenter 4) y)^2 :=
  read_fixed y 4 104 (by decide +kernel)

theorem read_S2 (y : K) : read y S2 = (eval (CenterAProduct.fixedCenter 7) y)^2 :=
  read_fixed y 7 182 (by decide +kernel)

theorem diff20 (y : K) : read y S2 - read y S0 = 312*(d : K)^2*read y b1 := by
  simp only [S2, S0, w2, w0, b1, w1, Packing.read, eval, Int.cast_neg, Int.cast_one,
    Int.cast_pow, Int.cast_ofNat, mul_zero, add_zero]
  ring

theorem diff21 (y : K) : read y S2 - read y S1 = 156*(d : K)^2*read y b0 := by
  simp only [S2, S1, w2, w1, b0, Packing.read, eval, Int.cast_neg, Int.cast_one,
    Int.cast_pow, Int.cast_ofNat, mul_zero, add_zero]
  ring

variable {y : K} {s pair : Expr}

theorem read_X0
    (hp : read y pair = (read y s - read y S0)*(read y s - read y S1)) :
    read y (X0 s pair) = (read y s - read y S1)*(read y s - read y S2) := by
  simp only [X0, Packing.read, hp, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← diff20]
  ring

theorem read_X1
    (hp : read y pair = (read y s - read y S0)*(read y s - read y S1)) :
    read y (X1 s pair) = (read y s - read y S0)*(read y s - read y S2) := by
  simp only [X1, Packing.read, hp, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← diff21]
  ring

theorem read_fit
    (hp : read y pair = (read y s - read y S0)*(read y s - read y S1)) :
    read y (fit s pair) = t y (read y s) := by
  simp only [fit, Packing.read, read_X0 hp, read_X1 hp, hp, t]

private theorem read_pairA (root : eval P y = 0) :
    read y pairA = (read y sq - read y S0)*(read y sq - read y S1) := by
  rw [pairA, read_v, PrimitiveAPairChain.eval_pair root, read_S0, read_S1, read_sq root]
  simp only [CenterAProduct.centerA, eval_sub, eval_scale, Int.cast_ofNat]
  rw [← neg_sub (eval (CenterAProduct.fixedCenter 1) y ^ 2),
      ← neg_sub (eval (CenterAProduct.fixedCenter 4) y ^ 2), neg_mul_neg]

private theorem ew2_scalar (D A Z E : K) (he : E = 17*A-54*D) :
    17*(4*A^2) - 2*(17*Z+108*D)*A + 108*D*Z = 2*E*(2*A-Z) := by rw [he]; ring

private theorem n108_scalar (D A E Δ : K) (he : E = 17*A-54*D)
    (hd : Δ = -54*((A-D)*(A-4*D)*(A-7*D))) :
    40*Δ + 135*D*(9*(4*A^2)-168*D*A-16*D^2) =
      108*(Δ+E*(18*D^2-15*D*A+2*A^2)) := by rw [he, hd]; ring

private theorem read_ew2 (root : eval P y = 0) :
    read y ew2 = 2*PrimitiveF.ellValue.read y*headCenter y 3 := by
  simp only [ew2, Packing.read, read_const, read_b4 root, read_a, read_z,
    Int.cast_mul, Int.cast_ofNat, D_read]
  exact ew2_scalar _ _ _ _ (ell_read y)

private theorem read_n108 (root : eval P y = 0) :
    read y n108 = 108*CondensedCubic.clearedN y := by
  simp only [n108, Packing.read, read_const, read_b4 root, read_a, CubicCoeffGate.δ, read_v,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, D_read]
  exact n108_scalar _ _ _ _ (ell_read y) (PrimitiveF.eval_deltaValue_factored root)

private theorem read_A (root : eval P y = 0) :
    15*(2*PrimitiveF.ellValue.read y*headCenter y 3)*t y ((headCenter y 3)^2) -
      16*(va : K)*read y G*(108*CondensedCubic.clearedN y)*eval u6.residue y = 0 := by
  have h := eval_Fa root
  simp only [Fa, Packing.read, read_ew2 root, read_n108 root, read_fit (read_pairA root),
    read_sq root, Int.cast_mul, Int.cast_ofNat] at h
  exact h

private theorem N_restore (D E g : K) :
    30*D^3*(E*g) = 5*D^2*(6*D*E)*g := by ring

theorem finish_opening (J R γ W t L g a b U : K)
    (h : γ*W*t = J*g*U) (ha : a = g*L) (hb : U = R*b) :
    J*R*(a*b) = γ*W*L*t := by
  rw [ha]
  rw [hb] at h
  calc
    _ = J*g*(R*b)*L := by ring
    _ = _ := by rw [← h]; ring

end

section
variable {K : Type*} [Field K] [CharZero K] {y : K}

noncomputable def R (y : K) : K :=
  29160*CondensedCubic.headScale K*(IntegerGuard.D : K)^6*
    (qEval ConstructorInternal.ell y*CondensedCubic.vanishing 1 (qEval aSeed y))

theorem D_ne_zero : (IntegerGuard.D : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (denominator_ne_zero ([1/13] ++ aSeed ++ mSeed))

theorem ell_ne_zero (root : eval P y = 0) : qEval ConstructorInternal.ell y ≠ 0 := by
  intro h
  have h' := ell_slot_mul root
  rw [h, mul_zero] at h'
  exact zero_ne_one h'

theorem E_ne_zero (root : eval P y = 0) : PrimitiveF.ellValue.read y ≠ 0 := by
  rw [PrimitiveF.eval_ellValue, (LegacyRead.eval_legacy_ell_delta_scaled root).1]
  exact mul_ne_zero (mul_ne_zero (by norm_num) D_ne_zero) (ell_ne_zero root)

private theorem N_read (root : eval P y = 0) :
    CondensedCubic.clearedN y = 5*(IntegerGuard.D : K)^2*PrimitiveF.ellValue.read y*
      qEval (vecAt selectedDefect 3) y := by
  rw [CondensedCubic.eval_clearedN root, PrimitiveF.eval_ellValue,
    (LegacyRead.eval_legacy_ell_delta_scaled root).1]
  exact N_restore _ _ _

private theorem A_restore (D d E W t G N g γ v C u : K)
    (hd : D = 13*d) (he : E ≠ 0) (hn : N = 5*D^2*E*g) (hv : γ*v = d^3*C)
    (hp : 15*(2*E*W)*t - 16*v*G*(108*N)*u = 0) :
    γ*W*t = (2*156^2*d^5*G)*g*(C*u) := by
  apply mul_left_cancel₀ (mul_ne_zero (show (30 : K) ≠ 0 by norm_num) he)
  calc
    _ = γ*(15*(2*E*W)*t) := by ring
    _ = (γ*v)*(16*G*(108*N)*u) := by rw [sub_eq_zero.mp hp]; ring
    _ = _ := by rw [hv, hn, hd]; ring

theorem eval_A (root : eval P y = 0) :
    (γ : K)*headCenter y 3*t y ((headCenter y 3)^2) =
      J y*qEval (vecAt selectedDefect 3) y*u6.read y := by
  have hv := congrArg (fun k : Int => (k : K)) scales.2.2
  simp only [Int.cast_mul, Int.cast_pow] at hv
  rw [Value.read, eval_scale]
  exact A_restore _ _ _ _ _ _ _ _ _ _ _ _ D_scale (E_ne_zero root) (N_read root) hv (read_A root)

/-- Point 3, using the actual reflected slot 6 and opening defect 3.
The right-hand side uses the D-scaled center, before physical unscaling. -/
theorem pointA (root : eval P y = 0) :
    J y*R y*((selectedDefectNumerator y).eval (qEval (vecAt clocks 3) y) *
      (selectedDefectNumerator y).eval (qEval (vecAt clocks 6) y)) =
    (γ : K)*headCenter y 3*qEval (vecAt factorHeads.2 3) y*t y ((headCenter y 3)^2) :=
  finish_opening _ _ _ _ _ _ _ _ _ _ (eval_A root)
    (eval_defectNumerator_opening root 3) (CubicCoeffGate.slot6 root)

#print axioms eval_A
#print axioms pointA
end
end RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit
