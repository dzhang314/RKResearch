module

public import RKCert.ReviewedNative.SDIRK8SixLevelFiltration
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

/-- `Reaches k j` means `k` actual nonzero edges, starting at stage `j` and
ending at one individual nonzero output. It is not a condition on `b (N^k)`.
For the strict tableau these are increasing chronological indices. -/
def Reaches (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (g : K) : ℕ → Fin s → Prop
  | 0,j => b j ≠ 0
  | k+1,j => ∃ i, edge A g i j ≠ 0 ∧ Reaches A b g k i

/-- Construct a seven-level certificate from the actual absence of seven-hop
paths. Reverse height is the greatest length, at most six, to a nonzero output;
its complement produces strictly increasing forward levels. -/
noncomputable def coverOfNoSeven (no : ∀ j, ¬ Reaches A b g 7 j) : LevelCover A b g := by
  classical
  let R (j : Fin s) (k : ℕ) := Reaches A b g k j
  let h (j : Fin s) := Nat.findGreatest (R j) 6
  let live (i : Fin s) := ∃ k ≤ 6, R i k
  have le (j) : h j≤6 := Nat.findGreatest_le _
  have reach {j} (hj : live j) : R j (h j) := by
    obtain ⟨k,hk,a⟩ := hj
    exact Nat.findGreatest_spec hk a
  refine ⟨live, fun i => 6-h i, ?_, ?_, ?_⟩
  · intro i _
    exact Nat.sub_le _ _
  · intro i hi
    exact ⟨0, by decide, hi⟩
  · intro i j hi e
    have next : R j (h i+1) := ⟨i, e, reach hi⟩
    have hi6 := le i
    have hj6 := le j
    have less : h i<6 := by
      by_contra! bad
      have fixed : h i=6 := by omega
      rw [fixed] at next
      exact no j next
    have inc : h i+1≤h j := Nat.le_findGreatest (by omega) next
    exact ⟨⟨h i+1,by omega,next⟩,by omega⟩

end RKResearch.Certified.Graded.SDIRKEightDepth
