module

public import AuditSDIRK8PrimitiveCCircuit
public import AuditSDIRK8OrbitalEval

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The primitive C packet reads the nodal orbital square. The theorem
does not use, construct, or check a stored reciprocal. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveC

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain
open scoped BigOperators

private theorem thirteen_num_den : (1/13 : ℚ).num = 1 ∧ (1/13 : ℚ).den = 13 := by
  decide +kernel

private theorem thirteen_dvd_D : 13 ∣ IntegerGuard.D := by
  have h := RationalResidue.denominator_dvd ([1/13] ++ aSeed ++ mSeed) (1/13) (by simp)
  rw [thirteen_num_den.2] at h
  exact h

private theorem zd_list : IntegerGuard.zd = [0, Int.ofNat (IntegerGuard.D / 13)] := by
  simp only [IntegerGuard.zd, clearDen, List.map_cons, List.map_nil, Rat.num_zero,
    thirteen_num_den.1, thirteen_num_den.2, zero_mul, one_mul, Int.ofNat_eq_natCast]

private def fixedHeads {R : Type*} [CommMonoid R] (t : Fin 5 → R) : R :=
  t 0*t 1*t 2

section
variable {K : Type*} [CommRing K]

private def centered (y : K) (i : Fin 5) : K :=
  2*eval (IntegerGuard.atClock i.val) y - eval IntegerGuard.zd y

private def fixedEdges (t : Fin 5 → K) : K :=
  ((t 0)^2-(t 1)^2)*((t 0)^2-(t 2)^2)*((t 1)^2-(t 2)^2)
private def fan (t : Fin 5 → K) (i : Fin 5) : K :=
  ((t 0)^2-(t i)^2)*((t 1)^2-(t i)^2)*((t 2)^2-(t i)^2)

private theorem read_center_fixed (y : K) (i : Fin 5) (k : Nat)
    (h : IntegerGuard.atClock i.val = [Int.ofNat (k*IntegerGuard.D)]) :
    centered y i = eval (CenterAProduct.fixedCenter k) y := by
  rw [centered, h, CenterAProduct.fixedCenter, eval_sub]
  simp only [eval, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, mul_zero, add_zero]
  ring

private theorem center0 (y : K) : centered y 0 = eval (CenterAProduct.fixedCenter 1) y := by
  apply read_center_fixed
  change [Int.ofNat IntegerGuard.D] = [Int.ofNat (1*IntegerGuard.D)]
  rw [Nat.one_mul]

private theorem center1 (y : K) : centered y 1 = eval (CenterAProduct.fixedCenter 4) y :=
  read_center_fixed y 1 4 rfl

private theorem center2 (y : K) : centered y 2 = eval (CenterAProduct.fixedCenter 7) y :=
  read_center_fixed y 2 7 rfl

private theorem center3 (y : K) : centered y 3 = eval CenterAProduct.centerA y := by
  change 2*eval IntegerGuard.ad y - eval IntegerGuard.zd y =
    eval (sub (scale 2 IntegerGuard.ad) IntegerGuard.zd) y
  simp only [eval_sub, eval_scale, Int.cast_ofNat]

private theorem center4 (y : K) : centered y 4 = eval CenterMProduct.centerM y := by
  change 2*eval IntegerGuard.md y - eval IntegerGuard.zd y =
    eval (sub (scale 2 IntegerGuard.md) IntegerGuard.zd) y
  simp only [eval_sub, eval_scale, Int.cast_ofNat]

private theorem fixedClock_formula (k : Nat) (y : K) :
    eval (CenterAProduct.fixedCenter k) y =
      ((IntegerGuard.D/13 : Nat) : K)*(26*(k : K)-y) := by
  have hD : (IntegerGuard.D : K) = (13 : K)*((IntegerGuard.D/13 : Nat) : K) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : K)) (Nat.mul_div_cancel' thirteen_dvd_D).symm
  rw [CenterAProduct.fixedCenter, eval_sub, zd_list]
  simp only [eval, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, Int.cast_zero, mul_zero, add_zero, zero_add]
  rw [hD]
  ring

private theorem fixedPoly_formula (y : K) :
    eval fixedResidue y = -((y-26)*(y-65)*(y-104)^2*(y-143)*(y-182)) := by
  simp only [fixedResidue, List.foldr_cons, List.foldr_nil, eval_mul, eval, Int.cast_neg,
    Int.cast_ofNat, Int.cast_one, mul_zero, add_zero, mul_one]
  ring

private theorem fixed_leaf_read (y : K) :
    fixedLeaf.read y = fixedHeads (centered y)*fixedEdges (centered y) := by
  simp only [Value.read, fixedLeaf, eval_scale, fixedPoly_formula, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast, fixedHeads,
    fixedEdges, center0, center1, center2, fixedClock_formula, Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem diff_a_read {y : K} (root : eval P y = 0) :
    PrimitiveAArm.differenceOut.read y = (centered y 2)^2-(centered y 3)^2 := by
  let r : Row := ⟨PrimitiveAArm.differenceOut,PrimitiveAArm.differenceWitness⟩
  have h : rowOK P (.lin 0 1 1 (-1)) r.witness PrimitiveAArm.fixedSevenLeaf
      PrimitiveAPairChain.variableLeaf r.out := PrimitiveAArm.prefix_checked.1
  have hq : PrimitiveAPairChain.variableLeaf.read y = (eval CenterAProduct.centerA y)^2 := by
    simpa only [PrimitiveAPairChain.variableLeaf, Value.read] using PrimitiveASquare.eval_square root
  have hr : PrimitiveAArm.differenceOut.read y =
      PrimitiveAArm.fixedSevenLeaf.read y - PrimitiveAPairChain.variableLeaf.read y := read_sub root h
  rw [hr, PrimitiveAArm.fixed_seven_read y, hq, center2 y, center3 y]

private theorem diff_m_read {y : K} (root : eval P y = 0) :
    PrimitiveMArm.differenceOut.read y = (centered y 2)^2-(centered y 4)^2 := by
  have h : rowOK P (.lin 0 1 1 (-1)) PrimitiveMArm.differenceRow.witness
      (PrimitiveMArm.fixedLeaf 7) PrimitiveMArm.squareOut PrimitiveMArm.differenceRow.out :=
    PrimitiveMArm.prefix_checked.1
  have hq : PrimitiveMArm.squareOut.read y = (PrimitiveMArm.centerLeaf.read y)^2 :=
    CenteredArm.square_read root PrimitiveMArm.centerLeaf PrimitiveMArm.squareRow PrimitiveMArm.square_checked
  have hr : PrimitiveMArm.differenceOut.read y =
      (PrimitiveMArm.fixedLeaf 7).read y - PrimitiveMArm.squareOut.read y := read_sub root h
  rw [hr, PrimitiveMArm.fixed_read 7 y, hq, PrimitiveMArm.center_read y, center2 y, center4 y]
end

private theorem five_prod {R : Type*} [CommMonoid R] (t : Fin 5 → R) :
    (∏ i, t i) = fixedHeads t*t 3*t 4 := by
  rw [Fin.prod_univ_five, fixedHeads]

/-- This step is just a regrouping; no factor is canceled. -/
theorem orbital_square_join {R : Type*} [CommMonoid R]
    (f a m j g h e s c q : R)
    (hs : s = ((f*j)*e)*(a*g)*(m*h)) (hc : c = s^2)
    (hq : q = (f*a*m)*(j*(g*h*e))^2) :
    c = (f*a*m)*q := by
  rw [hc, hs, hq]
  simp only [pow_two]
  ac_rfl

theorem eval_grouped_of_gates {K : Type*} [CommRing K] {y : K} (root : eval P y = 0)
    (hc : traceOK P crossEnv crossOps crossRows)
    (ha : traceOK P aEnv aOps [aJoinRow])
    (hm : traceOK P mEnv mOps [fullJoinRow])
    (hl : traceOK P loEnv loOps [lowSquareRow])
    (hx : traceOK P mixEnv mixOps [middleProductRow])
    (hh : traceOK P hiEnv hiOps [highSquareRow])
    (hs : traceOK P sumEnv sumOps sumRows) :
    groupedRow.out.read y =
      (∏ i : Fin 5, (2*eval (IntegerGuard.atClock i.val) y - eval IntegerGuard.zd y)) *
        ((4 : K)^20 * eval (IntegerGuard.zProd ((List.range 5).map IntegerGuard.diffNum)) y) := by
  let t := centered y
  let e := (t 3)^2-(t 4)^2
  let q := (4 : K)^20 * eval (IntegerGuard.zProd ((List.range 5).map IntegerGuard.diffNum)) y
  change groupedRow.out.read y = (∏ i, t i)*q
  have hf : fixedLeaf.read y = fixedHeads t * fixedEdges t := fixed_leaf_read y
  have he : PrimitiveMArm.differenceOut.read y - PrimitiveAArm.differenceOut.read y = e := by
    rw [diff_m_read root, diff_a_read root]
    dsimp only [e, t]
    ring
  have hA : PrimitiveAArm.armOut.read y = t 3 * fan t 3 := by
    simpa only [t, fan, center0, center1, center2, center3] using PrimitiveAArm.eval_arm root
  have hM : PrimitiveMArm.armOut.read y = t 4 * fan t 4 := by
    simpa only [t, fan, center0, center1, center2, center4] using PrimitiveMArm.eval_arm_checked root
  have hp := prefix_read root hc ha hm
  rw [hf, he, hA, hM] at hp
  have hq : q = (∏ i, t i) * (fixedEdges t*(fan t 3*fan t 4*e))^2 :=
    IntegerGuard.eval_diffNum_five_orbital root
  rw [five_prod t] at hq ⊢
  exact orbital_square_join (fixedHeads t) (t 3) (t 4) (fixedEdges t) (fan t 3) (fan t 4)
    e (fullJoinRow.out.read y) (groupedRow.out.read y) q hp (square_read root hl hx hh hs) hq

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveC
