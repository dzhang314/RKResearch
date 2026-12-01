module

public import RKCert.ReviewedNative.SDIRK8PhysicalWordDefs

@[expose] public section

/-! Physical support of marked words, including strict edges which skip levels.
The active set need not coincide with nonzero output weights; it contains all their ancestors. -/
namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix
open scoped Matrix BigOperators
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

/-- Individual coefficient of the physical matrix `A-gI`. -/
def edge (A : Matrix (Fin s) (Fin s) K) (g : K) (i j : Fin s) : K :=
  A i j - if i=j then g else 0

/-- Any seven ordered levels covering the active ancestors, with arbitrary skipped
edges and output on any level. No restrictions on unobserved rows are needed. -/
structure LevelCover (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (g : K) where
  active : Fin s → Prop
  level : Fin s → ℕ
  bound : ∀ i, active i → level i ≤ 6
  weight : ∀ i, b i ≠ 0 → active i
  raises : ∀ i j, active i → edge A g i j ≠ 0 → active j ∧ level j < level i

/-- A physical hop expands using every strict coefficient, not only nearest neighbors. -/
theorem hop_sum (A : Matrix (Fin s) (Fin s) K) (g : K) (x : Fin s → K) (i : Fin s) :
    Op.eval A (hop g) x i = ∑ j, edge A g i j*x j := by
  change (∑ j, A i j*x j) - g*x i = _
  simp [edge, sub_mul, Finset.sum_sub_distrib, ite_mul]

namespace LevelCover
variable (D : LevelCover A b g)

def filt (k : ℕ) (x : Fin s → K) : Prop := ∀ i, D.active i → D.level i < k → x i=0

theorem bottom (x : Fin s → K) : D.filt 0 x := by
  intro i hi h
  omega

theorem hop_raises {k : ℕ} {x : Fin s → K} (h : D.filt k x) :
    D.filt (k+1) (Op.eval A (hop g) x) := by
  intro i hi hk
  rw [hop_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases z : edge A g i j = 0
  · simp [z]
  · obtain ⟨hj, hjk⟩ := D.raises i j hi z
    rw [h j hj (by omega), mul_zero]

theorem hp_raises (n : ℕ) {k : ℕ} {x : Fin s → K} (h : D.filt k x) :
    D.filt (k+n) (Op.eval A (hp g n) x) := by
  induction n with
  | zero => exact h
  | succ n ih => exact D.hop_raises ih

/-- The model mark is scaled by six; a monochromatic physical level makes it
raise support by one, whether or not the common clock is zero. -/
theorem mark_raises {k : ℕ} {x : Fin s → K} (h : D.filt k x)
    (clock : ∀ i, D.active i → D.level i=k → 6*nodes A i=asix g k) :
    D.filt (k+1) (Op.eval A (mark g k) x) := by
  intro i hi hk
  rw [eval_mark]
  by_cases z : D.level i < k
  · rw [h i hi z, mul_zero]
  · rw [clock i hi (by omega), sub_self, zero_mul]

theorem row_zero {x : Fin s → K} (h : D.filt 7 x) : row b x=0 := by
  change ∑ i, b i*x i = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases z : b i=0
  · simp [z]
  · have hi := D.weight i z
    have hv := D.bound i hi
    rw [h i hi (by omega), mul_zero]

include D in
theorem tall7_zero : row b (Op.eval A (hp g 7) 1)=0 :=
  D.row_zero (D.hp_raises 7 (D.bottom 1))

/-- Five strict hops and the two given physical clocks consume seven levels.
Adjacent marked levels are allowed; the two factors then act on the same vertex. -/
theorem pair_zero {r t : ℕ} (hrt : r<t) (ht : t≤6)
    (cr : ∀ i, D.active i → D.level i=r → 6*nodes A i=asix g r)
    (ct : ∀ i, D.active i → D.level i=t → 6*nodes A i=asix g t) :
    row b (Op.eval A (pair g r t) 1)=0 := by
  have h1 : D.filt r (Op.eval A (hp g r) 1) := by simpa using D.hp_raises r (D.bottom 1)
  have h2 := D.mark_raises h1 cr
  have h3 := D.hp_raises (t-r-1) h2
  rw [show r+1+(t-r-1)=t by omega] at h3
  have h4 := D.mark_raises h3 ct
  have h5 := D.hp_raises (6-t) h4
  rw [show t+1+(6-t)=7 by omega] at h5
  exact D.row_zero h5

end LevelCover
end RKResearch.Certified.Graded.SDIRKEightDepth
