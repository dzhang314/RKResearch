module
import RKCert.ReviewedNative.AugmentedIntegerPacket
import RKResearch.ERK

open RKResearch RKResearch.Certified.Graded.AugmentedOrder

namespace AuditPacketConcrete

private def B (i j : Fin 3) : ℤ :=
  if i = 1 ∧ j = 0 then 3 else if i = 2 ∧ j = 0 then -6
    else if i = 2 ∧ j = 1 then 12 else 0

private def bD (i : Fin 3) : ℤ := if i = 1 then 4 else 1

private def T : ℕ → IntegerPacket 3
  | 1 => ⟨1, 1, fun _ => 0, fun _ => 1⟩
  | 2 => ⟨1, 5, fun _ => 1, fun _ => (fun i => 5*i.val, 10)⟩
  | _ => ⟨2, 10, fun i => if i = 0 then 1 else 2,
        fun i => if i = 0 then (fun j => if j = 1 then 10 else 0, 20)
          else (fun j => if j = 2 then 10 else 0, 5)⟩

private def Y (n : ℕ) (i : Fin (T n).rank) : ICol 3 :=
  branch B 6 n ((T n).rows i)

private theorem closed (a n : ℕ) (ha : 0 < a) (hn : 0 < n) (hp : a+n ≤ 3) :
    ∀ i j, (T (a+n)).rep ((T a).rows i * Y n j) := by
  rcases (show a=1 ∧ n=1 ∨ a=1 ∧ n=2 ∨ a=2 ∧ n=1 from by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem silent (n : ℕ) (hn : 0 < n) (hp : n ≤ 3) :
    ∀ i, balance bD 6 n ((T n).rows i) = 0 := by
  rcases (show n=1 ∨ n=2 ∨ n=3 from by omega) with rfl | rfl | rfl <;> decide +kernel

/-- The interpolation multiplier five need not be a unit in R. -/
private theorem orderThree {R : Type*} [CommRing R] [Nontrivial R] (h₆ : IsUnit (6 : R)) :
    ∃ (A : Matrix (Fin 3) (Fin 3) R) (b : Fin 3 → R), ERK A ∧ HasOrder 3 A b ∧ ¬ HasOrder 4 A b := by
  let f := Int.castRingHom R
  have cast6 : f 6 = 6 := by simp [f]
  obtain ⟨d, hd⟩ := h₆
  rw [← cast6] at hd
  let A := (↑d⁻¹ : R) • Matrix.map B f
  let b := (↑d⁻¹ : R) • (f ∘ bD)
  have hu : f 6 * (↑d⁻¹ : R) = 1 := by rw [← hd]; exact d.mul_inv
  have hA : Matrix.map B f = f 6 • A := by
    change _ = f 6 • ((↑d⁻¹ : R) • Matrix.map B f)
    rw [smul_smul, hu, one_smul]
  have hb : f ∘ bD = f 6 • b := by
    change _ = f 6 • ((↑d⁻¹ : R) • (f ∘ bD))
    rw [smul_smul, hu, one_smul]
  have zeros : ∀ i j : Fin 3, i ≤ j → B i j = 0 := by decide
  have hERK : ERK A := by
    intro i j hij
    change (↑d⁻¹ : R) * f (B i j) = 0
    rw [zeros i j hij, map_zero, mul_zero]
  refine ⟨A, b, hERK, ?_, fun h4 => by have := hERK.order_le_stages h4; omega⟩
  exact IntegerPacket.hasOrder f hA hb ⟨d,hd⟩ T Y
    (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩)
    (fun n hn hp => by
      rcases (show n=1 ∨ n=2 ∨ n=3 from by omega) with rfl | rfl | rfl <;> decide)
    (fun _ _ _ _ _ => rfl) closed silent

#print axioms orderThree

end AuditPacketConcrete
