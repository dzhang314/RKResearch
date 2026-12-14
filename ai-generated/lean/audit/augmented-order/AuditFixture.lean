module
import RKCert.ReviewedNative.AugmentedOrderCertificate
import Mathlib.Data.ZMod.Basic

open RKResearch RKResearch.Certified.Graded.AugmentedOrder
open scoped FiniteRootedTree

namespace AuditFixture

private def B : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if i = 1 ∧ j = 0 then 3 else if i = 2 ∧ j = 0 then -6
    else if i = 2 ∧ j = 1 then 12 else 0

private def bD : Fin 3 → ℤ := fun i => if i = 1 then -296 else 151

private abbrev E := Augmented (Fin 3) ℤ
private def second : E := graft B 6 1 1 1
private def bush : E := graft B 6 1 second 1
private def tall : E := graft B 6 2 1 second

private def gen (n : ℕ) : Set E :=
  if n = 1 then {1} else if n = 2 then {second} else {bush, tall}

private def f (m : ℕ) : ℤ →+* ZMod m := Int.castRingHom _

private def A (m : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod m) :=
  (21 : ZMod m) • B.map (f m)

private def b (m : ℕ) : Fin 3 → ZMod m :=
  (21 : ZMod m) • (f m ∘ bD)

private theorem cast6 (m : ℕ) : f m 6 = (6 : ZMod m) := by simp [f]

private theorem scalingA (m : ℕ) (eq : (6 * 21 : ZMod m) = 1) :
    B.map (f m) = f m 6 • A m := by
  rw [cast6, A, smul_smul, eq, one_smul]

private theorem scalingb (m : ℕ) (eq : (6 * 21 : ZMod m) = 1) :
    f m ∘ bD = f m 6 • b m := by
  rw [cast6, b, smul_smul, eq, one_smul]

private theorem scaleUnit (m : ℕ) (eq : (6 * 21 : ZMod m) = 1) :
    IsUnit (f m 6) := by
  rw [cast6]
  exact IsUnit.of_mul_eq_one _ eq

/-- The order-3 fixture in check_integral_span.py, now over Z/25Z. -/
private theorem order25 : HasOrder 3 (A 25) (b 25) := by
  refine hasOrder_of_closed (f 25) (scalingA 25 (by decide)) (scalingb 25 (by decide))
    (scaleUnit 25 (by decide)) (fun n => Submodule.span ℤ (gen n)) ?_ ?_ ?_
  · exact Submodule.subset_span (by simp [gen])
  · intro a n ha hn hp x hx y hy
    apply graft_mem_of_generator_pairs _ hx hy
    rcases (show a=1 ∧ n=1 ∨ a=1 ∧ n=2 ∨ a=2 ∧ n=1 from by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      intro u hu v hv
      simp [gen] at hu hv
      subst u
      subst v
      apply Submodule.subset_span
      simp [gen, second, bush, tall]
  · intro n hn hp
    apply Submodule.span_le.mpr
    intro v hv
    rcases (show n=1 ∨ n=2 ∨ n=3 from by omega) with rfl | rfl | rfl
    · have e : v = 1 := by simpa [gen] using hv
      subst v
      change f 25 (balance bD 6 1 1) = 0
      decide
    · have e : v = second := by simpa [gen] using hv
      subst v
      change f 25 (balance bD 6 2 second) = 0
      decide
    · have e : v = bush ∨ v = tall := by simpa [gen] using hv
      rcases e with rfl | rfl
      · change f 25 (balance bD 6 3 bush) = 0
        decide
      · change f 25 (balance bD 6 3 tall) = 0
        decide

private theorem notOrder125 : ¬ HasOrder 3 (A 125) (b 125) := by
  intro h
  let t : FiniteRootedTree := (.leaf ◂ .leaf) ◂ .leaf
  have ht := (hasOrder_iff_exactSpan_le (f 125) (scalingA 125 (by decide))
    (scalingb 125 (by decide)) (scaleUnit 125 (by decide))).mp h
    _ t.order.pos (by decide : (t.order : ℕ) ≤ 3) (column_mem_exactSpan B 6 t)
  change f 125 (balance bD 6 3 (column B 6 t)) = 0 at ht
  have ne : f 125 (balance bD 6 3 (column B 6 t)) ≠ 0 := by decide
  exact ne ht

#print axioms order25
#print axioms notOrder125

end AuditFixture
