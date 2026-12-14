module

public import AuditSDIRK8ForkNonzero
public import AuditSDIRK8ForkVandermonde
public import AuditQuadraticFit
import all AuditQuadraticFit
import all RKReflectedNodal
import all AuditCubicReadoutsJoin
import all AuditSDIRK8CenteredMomentSemantic
import all AuditSDIRK8LegacyL
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The reflected G0 equality lets us read the unreflected square from
the odd part of the very same cubic. No new physical reads. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.ForkGate

open IntegerPolyRootReplay
open IntegerPolyRootReplay.Packing (read)
open IntegerPolyRootReplay.RationalResidue (qEval denominator_ne_zero)
open IntegerPolyRootReplay.ScaledResidueChain (Value)
open ConstructorInternal (clocks vecAt z factorHeads)
open IntegerGuard (D Dlambda)
open CenteredF (headCenter headQ)
open scoped BigOperators

set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

noncomputable section
variable {K : Type*} [Field K] [CharZero K] {y : K}

private abbrev x (y : K) (i : Fin 10) := qEval (vecAt clocks i.val) y
private abbrev b (y : K) (i : Fin 10) := qEval (rawWeightOf tableau i) y
private abbrev g (y : K) (i : Fin 10) := qEval (vecAt selectedDefect i.val) y
private abbrev p (y : K) (i : Fin 10) := (selectedDefectNumerator y).eval (x y i)
private abbrev L (y : K) (i : Fin 5) := qEval (vecAt factorHeads.2 i.val) y
private abbrev Z (y : K) := (D : K)*qEval z y
private abbrev Q (y : K) (i : Fin 5) := (headQ i).read y
private abbrev S (y : K) (i : Fin 5) := (headCenter y i)^2
private abbrev Cc (y : K) (i : Fin 3) := (actualC i).read y
private abbrev hstage (i : Fin 5) : Fin 10 := ReflectedNodal.head i
private abbrev U (y : K) (i : Fin 5) := g y (hstage i) + g y (hstage i).rev
private abbrev theta (y : K) (i : Fin 5) :=
  4*Cc y 0+Z y*(4*Cc y 1+3*(Z y*Cc y 2))+Cc y 2*S y i

def ordinarySquare (y : K) : K := ∑ i : Fin 10, qEval (rawWeightOf tableau i) y *
  (qEval (vecAt selectedDefect i.val) y)^2

omit [CharZero K] in
private theorem b_reflect (y : K) (i : Fin 10) : b y i.rev = b y i :=
  congrArg (fun q => qEval q y) (raw_selected_weight_reflected i)

private theorem square_reduce (root : eval P y = 0) :
    ordinarySquare y = ∑ i : Fin 5, b y (hstage i)*(U y i)^2 := by
  have h0 := (QuadraticFit.eval_selected_double_defects root).1
  simp only [selectedEvenDoubleDefect, Nat.mul_zero, pow_zero, mul_one] at h0
  change (∑ i : Fin 10, b y i*(g y i.rev*g y i)) = 0 at h0
  have hpair : (∑ i : Fin 10, b y i*(g y i.rev*g y i)) =
      ∑ i : Fin 5, 2*b y (hstage i)*(g y (hstage i).rev*g y (hstage i)) := by
    rw [ReflectedNodal.sum_univ_reflected (n := 5)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b_reflect y, Fin.rev_rev]
    ring
  rw [hpair] at h0
  calc
    _ = ordinarySquare y + (∑ i : Fin 5, 2*b y (hstage i)*(g y (hstage i).rev*g y (hstage i))) := by
      rw [h0, add_zero]
    _ = _ := by
      change (∑ i : Fin 10, b y i*(g y i)^2) +
        (∑ i : Fin 5, 2*b y (hstage i)*(g y (hstage i).rev*g y (hstage i))) = _
      rw [ReflectedNodal.sum_univ_reflected (n := 5), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [b_reflect y]
      dsimp only [U]
      ring

omit [CharZero K] in
private theorem s_read (root : eval P y = 0) (i : Fin 5) :
    read y (actualS i) = S y i := by
  fin_cases i
  · exact (QuadraticFit.S0_eq y).symm
  · exact (QuadraticFit.S1_eq y).symm
  · exact (QuadraticFit.S2_eq y).symm
  · exact CubicCoeffGate.read_sq root
  · exact (eval_scale _ _ y).symm.trans (CenteredF.eval_mSquare root)

private theorem q_ident (i : Fin 5) : actualQ i = headQ i := by
  fin_cases i <;> rfl

private theorem z_read (y : K) : read y CubicCoeffGate.z = Z y :=
  (CubicCoeffGate.read_z y).trans (LegacyRead.legacy_z_scale y)

private theorem read_numerator (root : eval P y = 0) :
    read y numerator = scalar (S y) (Q y) (Z y) (Cc y 0) (Cc y 1) (Cc y 2) := by
  rw [numerator, read_cofNum, z_read]
  have hc (i : Fin 3) : read y (CubicCoeffGate.v (actualC i)) = Cc y i :=
    (eval_scale _ _ y).symm
  have hS : read y ∘ actualS = S y := funext (s_read root)
  have hQ : read y ∘ CubicCoeffGate.v ∘ actualQ = Q y := by
    funext i
    simp only [Function.comp_apply]
    rw [q_ident]
    exact (eval_scale _ _ y).symm
  rw [hS, hQ, hc 0, hc 1, hc 2]

private theorem cubic_read (root : eval P y = 0) (t : K) :
    CubicCoeffGate.c0.read y + ((D : K)*t)*(Cc y 0 + ((D : K)*t)*
      (Cc y 1 + ((D : K)*t)*Cc y 2)) =
      QuadraticFit.R y*(selectedDefectNumerator y).eval t := by
  have h := (CondensedCubic.sharedCubicRead (CubicCoeffGate.coefficients root) ((D : K)*t)).trans
    (CondensedCubic.eval_scaledCubicRead root t)
  change CubicCoeffGate.c0.read y + ((D : K)*t)*(Cc y 0 + ((D : K)*t)*
    (Cc y 1 + ((D : K)*t)*(Cc y 2+((D : K)*t)*0))) = _ at h
  simp only [mul_zero, add_zero] at h
  exact h

private theorem odd_scalar {T : Type*} [CommRing T] (z x c0 c1 c2 c3 : T) :
    4*((c0+x*(c1+x*(c2+x*c3))) -
      (c0+(z-x)*(c1+(z-x)*(c2+(z-x)*c3)))) =
    (2*x-z)*(4*c1+z*(4*c2+3*(z*c3))+c3*(2*x-z)^2) := by ring

private theorem odd_read (root : eval P y = 0) (i : Fin 5) :
    4*QuadraticFit.R y*(p y (hstage i)-p y (hstage i).rev) =
      headCenter y i*theta y i := by
  have hx := cubic_read root (x y (hstage i))
  have ht := cubic_read root (x y (hstage i).rev)
  have hZ : (D : K)*x y (hstage i).rev = Z y-(D : K)*x y (hstage i) := by
    show (D : K)*qEval (vecAt clocks (hstage i).rev.val) y = _
    rw [eval_selected_clock_reflected root, mul_sub]
  rw [hZ] at ht
  have hW : headCenter y i = 2*((D : K)*x y (hstage i))-Z y := by
    rw [QuadraticFit.head_physical]
    change (D : K)*(2*x y (hstage i)-qEval z y) = 2*((D : K)*x y (hstage i))-(D : K)*qEval z y
    ring
  rw [mul_assoc, mul_sub, ← hx, ← ht, hW]
  change _ = _ * (4*Cc y 0 + Z y*(4*Cc y 1+3*(Z y*Cc y 2)) + Cc y 2*S y i)
  rw [show S y i = (2*((D : K)*x y (hstage i))-Z y)^2 by unfold S; rw [hW]]
  exact odd_scalar _ _ _ _ _ _

private theorem hweight (root : eval P y = 0) (i : Fin 5) :
    b y (hstage i) = L y i * Lagrange.nodalWeight Finset.univ (x y) (hstage i) := by
  have h := eval_selected_nodal_weight_read root (hstage i)
  exact h.trans (congrArg₂ (· * ·) (eval_legacy_L_nodal_pair root i).1.symm rfl)

private theorem rweight (root : eval P y = 0) (i : Fin 5) :
    b y (hstage i).rev = (-L y i)*Lagrange.nodalWeight Finset.univ (x y) (hstage i).rev := by
  have h := eval_selected_nodal_weight_read root (hstage i).rev
  exact h.trans (congrArg₂ (· * ·) (eval_legacy_L_nodal_pair root i).2.symm rfl)

private theorem hw_nonzero (root : eval P y = 0) (i : Fin 5) : headCenter y i ≠ 0 := by
  rw [QuadraticFit.head_physical]
  exact mul_ne_zero QuadraticFit.D_ne_zero (ReflectedNodal.centered_ne_zero _ _
    (eval_selected_clock_injective root) (eval_selected_clock_reflected root) i)

private theorem hwQ (root : eval P y = 0) (i : Fin 5) :
    headCenter y i * Q y i = CondensedCubic.headScale K * L y i :=
  CondensedCubic.eval_headL root i

private theorem hH : CondensedCubic.headScale K ≠ 0 := by
  unfold CondensedCubic.headScale
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
    (Nat.cast_ne_zero.mpr (denominator_ne_zero lambdaSeed))) QuadraticFit.D_ne_zero

private theorem odd_defect (root : eval P y = 0) (i : Fin 5) :
    4*QuadraticFit.R y*Q y i*U y i = CondensedCubic.headScale K*theta y i := by
  have cancel (i : Fin 10) (l : K)
      (hb : b y i = l * Lagrange.nodalWeight Finset.univ (x y) i) : l*g y i = p y i := by
    apply mul_right_cancel₀ (Lagrange.nodalWeight_ne_zero
      (eval_selected_clock_injective root).injOn (Finset.mem_univ i))
    calc
      _ = (l * Lagrange.nodalWeight Finset.univ (x y) i)*g y i := by ac_rfl
      _ = _ := by rw [← hb]; exact eval_selected_nodal_defect_read root i
  have hh := cancel _ _ (hweight root i)
  have ht := cancel _ _ (rweight root i)
  have pU : L y i * U y i = p y (hstage i)-p y (hstage i).rev := by
    rw [← hh, ← ht, neg_mul]
    dsimp only [U]
    ring
  apply mul_left_cancel₀ (hw_nonzero root i)
  calc
    _ = 4*QuadraticFit.R y*(headCenter y i*Q y i)*U y i := by ring
    _ = CondensedCubic.headScale K*(4*QuadraticFit.R y*(L y i*U y i)) := by rw [hwQ root i]; ring
    _ = _ := by rw [pU, odd_read root i]; ac_rfl

private theorem cleared_weight (root : eval P y = 0) (i : Fin 5) :
    CondensedCubic.headScale K * b y (hstage i) * localSlope (S y) i =
      256*(D : K)^9*Q y i := by
  let W := ReflectedNodal.centered (x y) (qEval z y) i
  let dP := ∏ j ∈ Finset.univ.erase (hstage i), (x y (hstage i)-x y j)
  let v := ∏ j ∈ Finset.univ.erase i,
    (ReflectedNodal.square (x y) (qEval z y) i-ReflectedNodal.square (x y) (qEval z y) j)
  have hp : dP ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (fun e =>
      (Finset.mem_erase.mp hj).1 ((eval_selected_clock_injective root) e).symm))
  have hdP : (256 : K)*dP = W*v := by
    have rr := ReflectedNodal.nodalDen_head (x y) (qEval z y) (eval_selected_clock_reflected root) i
    rw [show (4 : K)^(5-1) = 256 by norm_num] at rr
    exact rr
  have hd : localSlope (S y) i = (D : K)^8*v := by
    rw [localSlope_eq_finset]
    have eq (j : Fin 5) :
        S y i-S y j = (D : K)^2*(ReflectedNodal.square (x y) (qEval z y) i -
          ReflectedNodal.square (x y) (qEval z y) j) := by
      simp only [S, QuadraticFit.head_physical, mul_pow, ReflectedNodal.square, mul_sub]
    simp only [eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul]
  have hb : b y (hstage i)*dP = L y i := by
    rw [hweight root i, Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]
    change (L y i*dP⁻¹)*dP = L y i
    rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]
  apply mul_right_cancel₀ hp
  calc
    _ = (CondensedCubic.headScale K * (b y (hstage i)*dP))*localSlope (S y) i := by ring
    _ = ((D : K)*W*Q y i)*((D : K)^8*v) := by
      rw [hb, ← hwQ root i, hd, QuadraticFit.head_physical]
    _ = (D : K)^9*Q y i*(W*v) := by ring
    _ = _ := by rw [← hdP]; ring

/-- The unreflected square is nonzero, without paying any new affine word. -/
theorem ordinarySquare_ne_zero (root : eval P y = 0) : ordinarySquare y ≠ 0 := by
  let H := CondensedCubic.headScale K
  let R := QuadraticFit.R y
  let A := 16*(D : K)^9*H
  let f (i : Fin 5) := b y (hstage i)*(U y i)^2
  have hA : A ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ QuadraticFit.D_ne_zero)) hH
  have point (i : Fin 5) :
      R^2*f i*(Q y i*localSlope (S y) i) = A*(theta y i*theta y i) := by
    apply mul_left_cancel₀ (mul_ne_zero (show (16 : K) ≠ 0 by norm_num) (hH (K := K)))
    calc
      _ = 16*R^2*Q y i*(U y i)^2*(H*b y (hstage i)*localSlope (S y) i) := by
        dsimp only [f]
        ring
      _ = 256*(D : K)^9*(4*R*Q y i*U y i)^2 := by
        rw [show H*b y (hstage i)*localSlope (S y) i = _ from cleared_weight root i]
        ring
      _ = _ := by rw [show 4*R*Q y i*U y i = _ from odd_defect root i]; dsimp only [A, H]; ring
  have e := clear_sum (S y) (Q y) f (Z y) (Cc y 0) (Cc y 1) (Cc y 2) (R^2) A point
  have hs : ((List.finRange 5).map f).sum = ordinarySquare y := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange, square_reduce root]
  rw [hs, ← read_numerator root] at e
  intro bad
  rw [bad, mul_zero] at e
  exact (mul_ne_zero hA (numerator_ne_zero root)) e.symm

#print axioms ordinarySquare_ne_zero
end
end RKResearch.Certified.SDIRK8ACWordWitness.ForkGate
