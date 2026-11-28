module

public import RKCert.ReviewedNative.CubicQuadraticQuadraticCore
public import RKCert.ReviewedNative.CubicCubicQuadraticReplay
import Mathlib.Tactic.Ring

@[expose] public section

/-! Integer coordinates in a fixed monic cubic–quadratic–quadratic tower.
The interpretation is sound in any commutative ring equipped with roots
of the indicated three monic relations; no injectivity is used. -/
namespace RKResearch.Certified.CubicQuadraticQuadraticReplay
open CubicCubicQuadraticReplay (v2 val3 val3_pack val3_add v2_c2 v2_a2 v2_m2)

section Proofs
variable {R : Type*} [CommRing R]
def val6 (x y : R) : C6 → R := v2 (val3 x) y
def val (x y z : R) : C12 → R := v2 (val6 x y) z

structure Roots (D : Reductions) (x y z : R) : Prop where
  inner : x^3 = val3 x D.inner
  middle : y^2 = val6 x y D.middle
  outer : z^2 = val x y z D.outer

@[simp] theorem val6_pack (x y : R) (i : Int) : val6 x y (pack6 i) = i :=
  v2_c2 (val3_pack x) y i
@[simp] theorem val_pack (x y z : R) (i : Int) : val x y z (pack i) = i :=
  v2_c2 (val6_pack x y) z i
theorem val6_add (x y : R) (u v : C6) : val6 x y (add6 u v) = val6 x y u+val6 x y v :=
  v2_a2 (val3_add x) y u v
theorem val_add (x y z : R) (u v : C12) : val x y z (add u v) = val x y z u+val x y z v :=
  v2_a2 (val6_add x y) z u v
theorem val3_mul {D : Reductions} {x : R} (hx : x^3=val3 x D.inner) (u v : C3) :
    val3 x (mul3 D u v) = val3 x u*val3 x v :=
  CubicCubicQuadraticReplay.v3_m3 Int.cast_add Int.cast_mul hx u v
theorem val6_mul {D : Reductions} {x y : R} (hx : x^3=val3 x D.inner)
    (hy : y^2=val6 x y D.middle) (u v : C6) :
    val6 x y (mul6 D u v) = val6 x y u*val6 x y v :=
  v2_m2 (val3_add x) (val3_mul hx) hy u v
theorem val_mul {D : Reductions} {x y z : R} (h : Roots D x y z) (u v : C12) :
    val x y z (mul D u v) = val x y z u*val x y z v :=
  v2_m2 (val6_add x y) (val6_mul h.inner h.middle) h.outer u v

theorem val3_sc (k : Int) (x : R) (u : C3) :
    val3 x (sc3 k u) = (k:R)*val3 x u := by
  simp only [sc3,CubicCubicQuadraticReplay.val3,CubicCubicQuadraticReplay.v3,Int.cast_mul]
  ring
theorem val6_sc (k : Int) (x y : R) (u : C6) :
    val6 x y (sc6 k u) = (k:R)*val6 x y u := by
  simp only [val6,v2,sc6,val3_sc]
  ring

theorem val_sc (k : Int) (x y z : R) (u : C12) :
    val x y z (sc k u) = (k:R)*val x y z u := by
  simp only [val,v2,sc,val6_sc]
  ring

theorem pack_of_scalar (u : C12)
    (hu : u.2=pack6 0 ∧ u.1.2=pack3 0 ∧ u.1.1.2=(0,0)) :
    u = pack u.1.1.1 := by
  apply Prod.ext
  · apply Prod.ext
    · exact Prod.ext rfl hu.2.2
    · exact hu.2.1
  · exact hu.1

theorem val_smul {D : Reductions} {x y z : R} (h : Roots D x y z) (u v : C12) :
    val x y z (smul D u v) = val x y z u*val x y z v := by
  unfold smul
  split
  next hu =>
    rw [val_sc,pack_of_scalar u hu,val_pack]
    rfl
  next =>
    split
    next hv =>
      rw [val_sc,←val_pack x y z v.1.1.1,←pack_of_scalar v hv,mul_comm]
    next => exact val_mul h u v
end Proofs
end RKResearch.Certified.CubicQuadraticQuadraticReplay

#print axioms RKResearch.Certified.CubicQuadraticQuadraticReplay.val_smul
