module

public import RKCert.ReviewedNative.GradedColumns
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The four shrinking new-block probes of the real eighteen-stage
Hermite fold. Only the true affine H-action and the one further
YH-action are used, including on the triple A-chain. -/
namespace RKResearch.Certified.Graded.DIRK13Hermite

open scoped Matrix
variable {ν : Type*}
local notation "V" => (ν → ℝ)

abbrev P6 (G H y : V) : Submodule ℝ V :=
  Submodule.span ℝ ({G,H,y*H,y^2*H,y^3*H} : Set V)
abbrev P7 (G H y : V) : Submodule ℝ V :=
  Submodule.span ℝ ({G,H,y*H} : Set V)
abbrev P8 (G H : V) : Submodule ℝ V :=
  Submodule.span ℝ ({G,H} : Set V)
abbrev P9 (G : V) : Submodule ℝ V :=
  Submodule.span ℝ ({G} : Set V)

def probes (G H y : V) (d : ℕ) : Submodule ℝ V :=
  match d with
  | 6 => P6 G H y
  | 7 => P7 G H y
  | 8 => P8 G H
  | 9 => P9 G
  | _ => ⊥

private theorem memG6 (G H y : V) : G ∈ P6 G H y := Submodule.subset_span (by simp)
private theorem memYH6 (G H y : V) : y*H ∈ P6 G H y := Submodule.subset_span (by simp)
private theorem memYYH6 (G H y : V) : y^2*H ∈ P6 G H y := Submodule.subset_span (by simp)
private theorem memG7 (G H y : V) : G ∈ P7 G H y := Submodule.subset_span (by simp)
private theorem memH7 (G H y : V) : H ∈ P7 G H y := Submodule.subset_span (by simp)
private theorem memYH7 (G H y : V) : y*H ∈ P7 G H y := Submodule.subset_span (by simp)
private theorem memG8 (G H : V) : G ∈ P8 G H := Submodule.subset_span (by simp)

theorem probes_large (G H y : V) (d : ℕ) (hd : 10 ≤ d) : probes G H y d = ⊥ := by
  unfold probes
  split <;> first | omega | rfl

theorem probes_succ (G H y : V) (d : ℕ) (hd : 6 ≤ d) :
    probes G H y (d+1) ≤ probes G H y d := by
  by_cases h9 : 9 ≤ d
  · rw [probes_large _ _ _ _ (by omega)]; exact bot_le
  interval_cases d
  · apply Submodule.span_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with h|h|h <;> simp [h]
  · apply Submodule.span_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with h|h <;> simp [h]
  · apply Submodule.span_mono
    intro x hx
    simp_all


theorem probes_mono (G H y : V) {d e : ℕ} (hd : 6 ≤ d) (h : d≤e) :
    probes G H y e ≤ probes G H y d := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases ep : d=e+1
    · subst d; exact le_rfl
    · exact (probes_succ G H y e (by omega)).trans (ih (by omega))

section Actions
variable [Fintype ν]

structure ProbeLaws (N : Matrix ν ν ℝ) (G H y : V) where
  localG : ∃ κ : ℝ, y*G=κ • G
  aG : mat N.transpose G ∈ P8 G H
  affineH : ∃ a b : ℝ, mat N.transpose H = a • H + b • (y*H)
  aYH : mat N.transpose (y*H) ∈ P6 G H y

theorem ProbeLaws.stepN {N : Matrix ν ν ℝ} {G H y : V}
    (h : ProbeLaws N G H y) (d : ℕ) (hd : 6≤d) {z : V}
    (hz : z ∈ probes G H y (d+1)) : mat N.transpose z ∈ probes G H y d := by
  by_cases h9 : 9≤d
  · rw [probes_large _ _ _ _ (by omega), Submodule.mem_bot] at hz
    rw [hz, map_zero]
    exact (probes G H y d).zero_mem
  have ha : mat N.transpose H ∈ P7 G H y := by
    obtain ⟨α,β,hH⟩ := h.affineH
    rw [hH]
    exact (P7 G H y).add_mem ((P7 G H y).smul_mem _ (memH7 G H y))
      ((P7 G H y).smul_mem _ (memYH7 G H y))
  interval_cases d
  · have hh : P7 G H y ≤ (P6 G H y).comap (mat N.transpose) := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with eq|eq|eq <;> subst x
      · exact probes_mono G H y (show 6≤6 by decide) (show 6≤8 by decide) h.aG
      · exact probes_succ G H y 6 (by decide) ha
      · exact h.aYH
    exact hh hz
  · have hh : P8 G H ≤ (P7 G H y).comap (mat N.transpose) := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with eq|eq <;> subst x
      · exact probes_succ G H y 7 (by decide) h.aG
      · exact ha
    exact hh hz
  · have hh : P9 G ≤ (P8 G H).comap (mat N.transpose) := by
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact h.aG
    exact hh hz

theorem ProbeLaws.stepY {N : Matrix ν ν ℝ} {G H y : V}
    (h : ProbeLaws N G H y) (d : ℕ) (hd : 6≤d) {z : V}
    (hz : z ∈ probes G H y (d+1)) : y*z ∈ probes G H y d := by
  by_cases h9 : 9≤d
  · rw [probes_large _ _ _ _ (by omega), Submodule.mem_bot] at hz
    rw [hz, mul_zero]
    exact (probes G H y d).zero_mem
  obtain ⟨κ,hκ⟩ := h.localG
  interval_cases d
  · have hh : P7 G H y ≤ (P6 G H y).comap (diag y) := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with eq|eq|eq <;> subst x
      · change y*G ∈ P6 G H y
        rw [hκ]
        exact (P6 G H y).smul_mem _ (memG6 G H y)
      · exact memYH6 G H y
      · change y*(y*H) ∈ P6 G H y
        rw [← mul_assoc, ← pow_two]
        exact memYYH6 G H y
    exact hh hz
  · have hh : P8 G H ≤ (P7 G H y).comap (diag y) := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with eq|eq <;> subst x
      · change y*G ∈ P7 G H y
        rw [hκ]
        exact (P7 G H y).smul_mem _ (memG7 G H y)
      · exact memYH7 G H y
    exact hh hz
  · have hh : P9 G ≤ (P8 G H).comap (diag y) := by
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      change y*G ∈ P8 G H
      rw [hκ]
      exact (P8 G H).smul_mem _ (memG8 G H)
    exact hh hz

theorem ProbeLaws.stepC {N : Matrix ν ν ℝ} {G H y : V}
    (h : ProbeLaws N G H y) (d : ℕ) (hd : 6≤d) {z : V}
    (hz : z ∈ probes G H y (d+1)) : (1-y)*z ∈ probes G H y d := by
  rw [sub_mul, one_mul]
  exact (probes G H y d).sub_mem (probes_succ G H y d hd hz) (h.stepY d hd hz)

end Actions

/-- At grade d the only needed normalized reverse defects are j≤11−d. -/
structure ReadLaws (G H y : V) (D : ℕ → V) where
  d0 : D 0 = 0
  d1 : D 1 = 0
  d2 : D 2 ∈ P9 G
  d3 : D 3 ∈ P8 G H
  d4 : D 4 ∈ P7 G H y
  d5 : D 5 ∈ P6 G H y

theorem ReadLaws.paid {G H y : V} {D : ℕ→V} (h : ReadLaws G H y D)
    (d j : ℕ) (hd : 6≤d) (hj : d+j≤11) : D j ∈ probes G H y d := by
  have k : j≤5 := by omega
  interval_cases j
  · rw [h.d0]; exact (probes G H y d).zero_mem
  · rw [h.d1]; exact (probes G H y d).zero_mem
  · exact probes_mono G H y hd (show d≤9 by omega) h.d2
  · exact probes_mono G H y hd (show d≤8 by omega) h.d3
  · exact probes_mono G H y hd (show d≤7 by omega) h.d4
  · exact probes_mono G H y hd (show d≤6 by omega) h.d5

end RKResearch.Certified.Graded.DIRK13Hermite

#print axioms RKResearch.Certified.Graded.DIRK13Hermite.ProbeLaws.stepN
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.ReadLaws.paid
