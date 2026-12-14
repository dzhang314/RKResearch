module

public import AuditCubicReadouts
public import AuditSlot9CubicJoin
import all AuditSlot9CubicJoin
import all AuditSDIRK8CondensedCubic
import all AuditSDIRK8DefectCubic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

/-! Connect the four thin integer gates to the actual constructor.
All reductions in the coefficient ring are polynomial. Only the final
comparison of the cubic coefficients cancels a factor (68). -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CubicCoeffGate

open IntegerPolyRootReplay
open IntegerPolyRootReplay.ScaledResidueChain (Value)
open CondensedCubic (headL clearedN quadratic)
open ConstructorInternal (ell clocks vecAt)
open IntegerPolyRootReplay.RationalResidue (qEval)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

section
variable {K : Type*} [CommRing K]

private theorem read_v (y : K) (t : Value) :
    Packing.read y (v t) = t.read y := (eval_scale t.content t.residue y).symm

private theorem restore (y : K) (s : Int) (t : Value)
    (ok : s*(t.content / s) = t.content) :
    t.read y = (s : K) * Packing.read y (divided s t) := by
  rw [Value.read, eval_scale, ← ok, Int.cast_mul, mul_assoc]
  rfl

private theorem D_eq : D = Int.ofNat IntegerGuard.D := by decide +kernel

private theorem D_read : (D : K) = (IntegerGuard.D : K) := by
  simp only [D_eq, Int.ofNat_eq_natCast, Int.cast_natCast]

private theorem D_scale : (IntegerGuard.D : K) = 13*(d : K) := by
  rw [← D_read, D, Int.cast_mul, Int.cast_ofNat]

private theorem fixed (y : K) (i : Fin 5) (j : Int) (q : Value)
    (hc : sub (scale 2 (IntegerGuard.atClock i.val)) IntegerGuard.zd = scale d [j,-1])
    (hq : CenteredF.headQ i = q) :
    headL y i = (d : K)*Packing.read y (f j q) := by
  have h := congrArg (fun p => eval p y) hc
  simp only [eval_sub, eval_scale, Int.cast_ofNat] at h
  rw [headL, CenteredF.headCenter, h, hq, mul_assoc]
  simp only [f, Packing.read, read_v]

private theorem h0 (y : K) : headL y 0 = (d : K)*Packing.read y f0 :=
  fixed y 0 26 q0 (by decide +kernel) rfl

private theorem h1 (y : K) : headL y 1 = (d : K)*Packing.read y f1 :=
  fixed y 1 104 q1 (by decide +kernel) rfl

private theorem h2 (y : K) : headL y 2 = (d : K)*Packing.read y f2 :=
  fixed y 2 182 q2 (by decide +kernel) rfl

private theorem h3 (y : K) :
    headL y 3 = (2*eval IntegerGuard.ad y-eval IntegerGuard.zd y)*q3.read y := rfl

private theorem read_a (y : K) : Packing.read y a = eval IntegerGuard.ad y :=
  congrArg (fun p => eval p y) (show ad = IntegerGuard.ad by decide +kernel)

private theorem read_z (y : K) : Packing.read y z = eval IntegerGuard.zd y := by
  have hz : scale d [0,1] = IntegerGuard.zd := by decide +kernel
  rw [← hz, eval_scale]
  rfl

private theorem read_sq {y : K} (root : eval P y = 0) :
    Packing.read y sq = (2*eval IntegerGuard.ad y-eval IntegerGuard.zd y)^2 := by
  have hc : central = CenterAProduct.centerA := by decide +kernel
  have he : sq = .coeff CenteredF.squareAContent (.atom PrimitiveASquare.primitiveSquare) := by
    unfold sq
    rw [hc]
    rfl
  rw [he, Packing.read, Packing.read, ← eval_scale]
  have hs := PrimitiveASquare.eval_square root
  simpa only [CenterAProduct.centerA, eval_sub, eval_scale, Int.cast_ofNat,
    CenteredF.squareAContent] using hs

private theorem read_b4 {y : K} (root : eval P y = 0) :
    Packing.read y b4 = 4*(eval IntegerGuard.ad y)^2 := by
  simp only [b4, Packing.read, read_sq root, read_a, read_z, Int.cast_ofNat]
  ring

private theorem ell_read (y : K) :
    PrimitiveF.ellValue.read y = 17*eval IntegerGuard.ad y-54*(IntegerGuard.D : K) := by
  rw [PrimitiveF.eval_ellValue, IntegerGuard.ellNum, eval_sub, eval_scale]
  simp only [eval, Int.ofNat_eq_natCast, Nat.cast_mul,
    Nat.cast_ofNat, Int.cast_ofNat, mul_zero, add_zero]
  push_cast
  ring

private theorem read_const (y : K) (r : Int) : Packing.read y (const r) = (r : K) := by
  simp only [const, Packing.read, eval, mul_zero, add_zero]

-- Eliminate A^4 using K = -ell*delta and A^3 using delta.
private theorem n_scalar (D A Z E Δ k : K)
    (he : E = 17*A-54*D) (hd : Δ = -54*((A-D)*(A-4*D)*(A-7*D)))
    (hk : k = E*(-Δ)) :
    4*(315*D-170*Z)*Δ - 80*k +
      2295*D*((132*D-9*Z)*(4*A^2) +
        4*D*(42*Z-710*D)*A + 4*D^2*(504*D+4*Z)) =
    68*27*(Δ + E*(18*D^2-15*D*A+2*A^2))*(2*A-Z) := by
  rw [hk, he, hd]
  ring

private theorem n_read {y : K} (root : eval P y = 0) :
    Packing.read y n4 = 68*27*clearedN y*(2*eval IntegerGuard.ad y-eval IntegerGuard.zd y) := by
  simp only [n4, Packing.read, read_const, read_b4 root, read_a, read_z, δ, read_v,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, D_read]
  exact n_scalar _ _ _ _ _ _ (ell_read y) (PrimitiveF.eval_deltaValue_factored root)
    (CondensedK.eval_clearedK_product root)

private theorem arm_scalar (D A d E Δ f0 f1 f2 : K)
    (he : E = 17*A-54*D) (hd : Δ = -54*((A-D)*(A-4*D)*(A-7*D))) :
    5*d*(68*Δ-54*(17*1-54)*D*(4*A^2-4*11*D*A+4*28*D^2))*f0 +
    20*d*(68*Δ-54*(17*4-54)*D*(4*A^2-4*8*D*A+4*7*D^2))*f1 +
    11*d*(68*Δ-54*(17*7-54)*D*(4*A^2-4*5*D*A+4*4*D^2))*f2 =
    -216*E*quadratic D (d*f0) (d*f1) (d*f2) A := by
  rw [he, hd]
  unfold quadratic
  ring

private theorem arm_read {y : K} (root : eval P y = 0) :
    Packing.read y (arm 5 1 11 28 f0) + Packing.read y (arm 20 4 8 7 f1) +
      Packing.read y (arm 11 7 5 4 f2) =
      -216*PrimitiveF.ellValue.read y*
        quadratic (IntegerGuard.D : K) (headL y 0) (headL y 1) (headL y 2)
          (eval IntegerGuard.ad y) := by
  simp only [arm, Packing.read, read_const, read_b4 root, read_a, δ, read_v,
    Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat, Int.cast_one, D_read, h0, h1, h2]
  exact arm_scalar _ _ _ _ _ _ _ _ (ell_read y) (PrimitiveF.eval_deltaValue_factored root)

private theorem out0 {y : K} (ok : Packing.read y e0 = 0) :
    c0.read y = CondensedK.clearedK.read y *
      ((140*headL y 0+140*headL y 1+44*headL y 2)*(IntegerGuard.D : K)^2) -
      28*(IntegerGuard.D : K)^3*c3.read y := by
  simp only [e0, Packing.read, read_v, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at ok
  rw [restore y _ _ splits.1, ← sub_eq_zero.mp ok, Int.cast_pow, h0, h1, h2, D_scale]
  rw [show kt = CondensedK.clearedK by rfl]
  ring

private theorem out1 {y : K} (ok : Packing.read y e1 = 0) :
    c1.read y = -CondensedK.clearedK.read y *
      ((55*headL y 0+160*headL y 1+55*headL y 2)*(IntegerGuard.D : K)) +
      39*(IntegerGuard.D : K)^2*c3.read y := by
  simp only [e1, Packing.read, read_v, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg] at ok
  rw [restore y _ _ splits.2.1, ← sub_eq_zero.mp ok, Int.cast_pow, h0, h1, h2, D_scale]
  rw [show kt = CondensedK.clearedK by rfl]
  ring

private theorem out2 {y : K} (ok : Packing.read y e2 = 0) :
    c2.read y = CondensedK.clearedK.read y * (5*headL y 0+20*headL y 1+11*headL y 2) -
      12*(IntegerGuard.D : K)*c3.read y := by
  simp only [e2, Packing.read, read_v, Int.cast_mul, Int.cast_ofNat] at ok
  rw [restore y _ _ splits.2.2, ← sub_eq_zero.mp ok, h0, h1, h2, D_scale]
  rw [show kt = CondensedK.clearedK by rfl]
  ring

end

section
variable {K : Type*} [Field K] [CharZero K] {y : K}

private theorem out3 (root : eval P y = 0) (ok : Packing.read y e3 = 0) :
    c3.read y = 54*(18*clearedN y*headL y 3 - PrimitiveF.ellValue.read y *
      quadratic (IntegerGuard.D : K) (headL y 0) (headL y 1) (headL y 2)
        (eval IntegerGuard.ad y)) := by
  simp only [e3, Packing.read, read_v, Int.cast_ofNat, n_read root, arm_read root] at ok
  apply mul_left_cancel₀ (show (68 : K) ≠ 0 by norm_num)
  rw [← sub_eq_zero.mp ok, h3]
  ring

theorem coefficients (root : eval P y = 0) : CondensedCubic.slot9CubicCoefficients y := by
  obtain ⟨g0, g1, g2, g3⟩ := eval_gates root
  have hc := out3 root g3
  have a0 := out0 g0
  have a1 := out1 g1
  have a2 := out2 g2
  rw [hc] at a0 a1 a2
  exact ⟨a0,a1,a2,hc⟩

theorem slot9 (root : eval P y = 0) :
    Slot9Horner.out.read y = 29160*CondensedCubic.headScale K*(IntegerGuard.D : K)^6*
      (qEval ConstructorInternal.ell y*CondensedCubic.vanishing 1 (qEval aSeed y))*
      (selectedDefectNumerator y).eval (qEval (vecAt clocks 9) y) :=
  CondensedCubic.slot9CubicSemantic root (coefficients root)

#print axioms coefficients
#print axioms slot9
end
end RKResearch.Certified.SDIRK8ACWordWitness.CubicCoeffGate
