module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalSexticGeometry

@[expose] public section

/-! Calculate the finite-chart cross products from the actual three
pairing matrices at marks zero and one. No choice of a pivot, division
by a matrix entry, or generic-position hypothesis is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open Bivariate GridCircuit
variable {K : Type*} [Field K]

abbrev CellData := Kind → Bool → Bool → Bool → Outer

def modelTable (d : CellData) (g v a : K) (k : Kind) : Two K := fun i j =>
  Bivariate.value g v (d k i j false) + a * Bivariate.value g v (d k i j true)

def endCircuit (d : CellData) (right : Bool) (k : Kind) (i j : Bool) : Circuit :=
  match right with
  | false => .atom (d k i j false)
  | true => .plus (.atom (d k i j false)) (.atom (d k i j true))

def determinant (m : Bool → Bool → Circuit) : Circuit :=
  .minus (.times (m false false) (m true true)) (.times (m false true) (m true false))

def mixed (a t : Bool → Bool → Circuit) : Circuit :=
  .minus (.minus (.plus (.times (a false false) (t true true)) (.times (t false false) (a true true)))
      (.times (a false true) (t true false))) (.times (t false true) (a true false))

def gateCircuit (m : Kind → Bool → Bool → Circuit) : GateId → Circuit
  | .strict => determinant (m .hop)
  | .mass => mixed (m .mass) (m .hop)
  | .clock => mixed (m .clock) (m .hop)

def crossCircuit (d : CellData) (i j : GateId) : Circuit :=
  let s := gateCircuit (endCircuit d false)
  let t := gateCircuit (endCircuit d true)
  .minus (.times (t i) (s j)) (.times (t j) (s i))

def factorCircuit (z : ℤ) (n : Nat) : Circuit :=
  .times (.atom [.atom (shift [z] n)])
    (.atom [.atom [],.atom [],.atom [],.atom [-2],.atom [5],.atom [-4],.atom [1]])

def identity (d : CellData) (i j : GateId) (h : Outer) (z : ℤ) (n : Nat) : Circuit :=
  .minus (.times (.atom [.atom [64]]) (crossCircuit d i j)) (.times (factorCircuit z n) (.atom h))

theorem end_read (d : CellData) (g v : K) (right : Bool) :
    (fun k i j => atPoint g v (endCircuit d right k i j)) =
      modelTable d g v (if right then 1 else 0) := by
  funext k i j
  cases right <;> simp [endCircuit,modelTable,atPoint]

theorem gate_read (g v : K) (m : Kind → Bool → Bool → Circuit) (i : GateId) :
    atPoint g v (gateCircuit m i) = matrixGate (fun k i j => atPoint g v (m k i j)) i := by
  cases i <;> rfl

theorem cross_read (d : CellData) (g v : K) (i j : GateId) :
    atPoint g v (crossCircuit d i j) = twoPoint (modelTable d g v 0) (modelTable d g v 1) i j := by
  simp only [crossCircuit,atPoint,gate_read,end_read,twoPoint,Bool.false_eq_true,ite_false,ite_true]

theorem factor_read (z : ℤ) (n : Nat) (g v : K) :
    atPoint g v (factorCircuit z n) = (z:K)*g^n*v^3*(v-1)^2*(v-2) := by
  simp [factorCircuit,atPoint,Bivariate.value,Packing.read,eval_shift,eval]
  ring

theorem archived_zero [CharZero K] (d : CellData) (i j : GateId) (p : Outer)
    (z : ℤ) (n : Nat) (g v : K) (nz : (z:K) ≠ 0) (dg : g ≠ 0)
    (v0 : v ≠ 0) (v1 : v ≠ 1) (v2 : v ≠ 2)
    (original : twoPoint (modelTable d g v 0) (modelTable d g v 1) i j = 0)
    (checked : GridCircuit.check (identity d i j p z n) = true) :
    Bivariate.value g v p = 0 := by
  have h := GridCircuit.vanishes g v _ checked
  change Bivariate.value g v [.atom [64]] * atPoint g v (crossCircuit d i j) -
    atPoint g v (factorCircuit z n) * Bivariate.value g v p = 0 at h
  rw [cross_read,original,mul_zero,zero_sub,neg_eq_zero,factor_read] at h
  apply (mul_eq_zero.mp h).resolve_left
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero nz (pow_ne_zero _ dg))
    (pow_ne_zero _ v0)) (pow_ne_zero _ (sub_ne_zero.mpr v1))) (sub_ne_zero.mpr v2)

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
