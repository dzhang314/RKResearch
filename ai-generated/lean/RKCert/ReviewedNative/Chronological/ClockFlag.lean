module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod

import RKCert.ReviewedNative.ClockBlockDetection
import Lean.Elab.Tactic.Omega

public section

/-! # Flat portions of the chronological row flag

Work in the original field. The two clock masks separate the same
clock twice, without any assumption of distinct abscissae. -/

namespace RKResearch.Certified.Graded.Chronological

open Module RKCert.Endpoint

variable {K : Type*} [Field K] {n : ℕ}

local notation "E" => Fin n → K

/-- A subspace stable under the two-layer clock is stable under its
nilpotent part. Keep one clock in the first projection, then read that
same clock in the zero-first-component fiber. -/
theorem clock_twist_zero_first (x : E) (G : Submodule K (E × E))
    (stable : ∀ u v, (u, v) ∈ G → (x * u, x * v - u) ∈ G)
    {u v : E} (h : (u, v) ∈ G) : (0, u) ∈ G := by
  let U := G.map (LinearMap.fst K E E)
  let V := G.comap (LinearMap.inr K E E)
  have m : MaskInvariant x U := clock_mask_invariant (by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨_, stable a b hab, rfl⟩)
  have m' : MaskInvariant x V := clock_mask_invariant (by
    intro b hb
    change (0, x * b) ∈ G
    simpa only [mul_zero, sub_zero] using stable 0 b hb)
  have lift (t : K) : ∃ b, (blockMask x t u, b) ∈ G := by
    obtain ⟨⟨a, b⟩, hab, e⟩ := m t u ⟨(u, v), h, rfl⟩
    change a = blockMask x t u at e
    exact ⟨b, e ▸ hab⟩
  choose b hb using lift
  let w (t : K) := t • b t - (x * b t - blockMask x t u)
  have hw (t : K) : w t ∈ V := by
    have e : x * blockMask x t u = t • blockMask x t u := by
      funext i
      by_cases hi : x i = t <;> simp [blockMask, hi]
    have a := G.sub_mem (G.smul_mem t (hb t)) (stable _ _ (hb t))
    change (t • blockMask x t u - x * blockMask x t u, w t) ∈ G at a
    rwa [e, sub_self] at a
  have sum : assembleBlocks x w = u := by funext i; simp [w, blockMask]
  exact sum ▸ assembleBlocks_mem x m' w hw

/-- On a plateau every new row is a sum of an old row and a row
satisfying the clock identity. Modulo Q it therefore comes from
transporting a new row still supported on the old prefix P. -/
theorem rowFlag_plateau_le (x : E) (T : E →ₗ[K] E) (P Q L Y : Submodule K E)
    (pq : P ≤ Q) (p : ∀ z ∈ P, x * z ∈ P) (q : ∀ z ∈ Q, x * z ∈ Q)
    (inc : P ⊓ Q.comap T ≤ L) (flat : L ≤ P ⊓ Q.comap T ⊔ Y)
    (step : ∀ z ∈ L, z ∈ Y → x * z ∈ L ∧ T (x * z) = x * T z - z) :
    L ≤ (L ⊓ P).map T ⊔ Q := by
  let G := L.map (LinearMap.id.prod T) ⊔ P.prod Q
  have small (a b : E) (ha : a ∈ P) (hb : b ∈ Q) : (x * a, x * b - a) ∈ G :=
    Submodule.mem_sup_right ⟨p a ha, Q.sub_mem (q b hb) (pq ha)⟩
  have stable (u v : E) (h : (u, v) ∈ G) : (x * u, x * v - u) ∈ G := by
    obtain ⟨_, ⟨z, hz, rfl⟩, ⟨a, b⟩, ⟨ha, hb⟩, e⟩ := Submodule.mem_sup.mp h
    change (z + a, T z + b) = (u, v) at e
    cases e
    rw [mul_add, mul_add, add_sub_add_comm]
    refine G.add_mem (show (x * z, x * T z - z) ∈ G from ?_) (small a b ha hb)
    obtain ⟨d, hd, w, hw, rfl⟩ := Submodule.mem_sup.mp (flat hz)
    obtain ⟨hx, ht⟩ := step w ((L.add_mem_iff_right (inc hd)).mp hz) hw
    rw [map_add, mul_add, mul_add, add_sub_add_comm, ← ht]
    exact G.add_mem (small d (T d) hd.1 hd.2) (show (x * w, T (x * w)) ∈ G from Submodule.mem_sup_left ⟨_, hx, rfl⟩)
  intro z hz
  have h : (z, T z) ∈ G := Submodule.mem_sup_left ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, ⟨a, b⟩, ⟨ha, hb⟩, e⟩ :=
    Submodule.mem_sup.mp (clock_twist_zero_first x G stable h)
  change (y + a, T y + b) = (0, z) at e
  have yp : y ∈ P := by rw [eq_neg_of_add_eq_zero_left (Prod.mk.inj e).1]; exact P.neg_mem ha
  exact Submodule.mem_sup.mpr ⟨T y, ⟨y, ⟨hy, yp⟩, rfl⟩, b, hb, (Prod.mk.inj e).2⟩

/-- Rank-nullity on A modulo its target Q. -/
theorem finrank_sup_map_add_inf_comap {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] (A Q : Submodule K F) (T : F →ₗ[K] F) :
    finrank K (A.map T ⊔ Q : Submodule K F) + finrank K (A ⊓ Q.comap T : Submodule K F) =
      finrank K A + finrank K Q := by
  have rank (W : Submodule K F) :
      finrank K (W.map T) + finrank K (W ⊓ T.ker : Submodule K F) = finrank K W := by
    have b := (T.domRestrict W).finrank_range_add_finrank_ker
    rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      (W.equivSubtypeMap (T.ker.comap W.subtype)).finrank_eq, Submodule.map_comap_subtype] at b
  have a := rank A
  have b := rank (A ⊓ Q.comap T)
  have c := Submodule.finrank_sup_add_finrank_inf_eq (A.map T) Q
  rw [inf_assoc, inf_eq_right.mpr T.ker_le_comap, ← Submodule.map_inf_eq_map_inf_comap] at b
  omega

/-- On a plateau modulo Y we may charge the two endpoint intersections
to different spaces. The choice Y=C is the symmetric bound. -/
theorem rowFlag_plateau_cost (T : E →ₗ[K] E) (P Q L C Y : Submodule K E)
    (pq : P ≤ Q) (inc : P ⊓ Q.comap T ≤ L) (flat : L ≤ P ⊓ Q.comap T ⊔ Y)
    (coupled : L ≤ (L ⊓ P).map T ⊔ Q) :
    finrank K (P ⊓ Q.comap T ⊓ Y : Submodule K E) +
      finrank K (L ⊓ C : Submodule K E) + finrank K P ≤
        finrank K (P ⊓ C : Submodule K E) + finrank K (P ⊓ Y : Submodule K E) + finrank K Q := by
  let A := P ⊓ Q.comap T
  let S := L ⊓ P
  have chain : A ≤ S := le_inf inc inf_le_left
  have old := A.finrank_sup_add_finrank_inf_eq Y
  have mid := S.finrank_sup_add_finrank_inf_eq Y
  rw [show S ⊔ Y = A ⊔ Y from le_antisymm
    (sup_le (inf_le_left.trans flat) le_sup_right) (sup_le_sup_right chain Y)] at mid
  have left := Submodule.finrank_mono (inf_le_inf_right Y (inf_le_right : S ≤ P))
  have edge := S.finrank_sup_add_finrank_inf_eq C
  have new := L.finrank_sup_add_finrank_inf_eq C
  have order := Submodule.finrank_mono (sup_le_sup_right (inf_le_left : S ≤ L) C)
  have width := L.finrank_sup_add_finrank_inf_eq P
  have cost := finrank_sup_map_add_inf_comap S Q T
  rw [show S ⊓ Q.comap T = A from le_antisymm (le_inf
    (inf_le_left.trans inf_le_right) inf_le_right) (le_inf chain inf_le_right)] at cost
  have upper := Submodule.finrank_mono (sup_le coupled (pq.trans le_sup_right))
  have lower := Submodule.finrank_mono (inf_le_inf_right C (inf_le_right : S ≤ P))
  dsimp only [S, A] at *
  omega

end RKResearch.Certified.Graded.Chronological
