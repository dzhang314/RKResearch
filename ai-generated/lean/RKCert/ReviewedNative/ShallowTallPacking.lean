module
public import RKCert.ReviewedNative.ThreeGapDefect

@[expose] public section
namespace RKResearch.Certified.ShallowTallPacking
open RKResearch FiniteRootedTree TallCancellation ThreeGapDefect
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Extension by k unary roots. -/
def extend (k : ℕ) (t : FiniteRootedTree) : FiniteRootedTree :=
  match k with
  | 0 => t
  | k+1 => leaf ◂ extend k t

theorem extend_order (k : ℕ) (t : FiniteRootedTree) :
    ((extend k t).order : ℕ) = k + (t.order : ℕ) := by
  induction k with
  | zero => simp [extend]
  | succ k ih =>
    simp only [extend, FiniteRootedTree.order, PNat.add_coe, PNat.one_coe, ih]
    omega

theorem extend_height (k : ℕ) (t : FiniteRootedTree) :
    height (extend k t) = k + height t := by
  induction k with
  | zero => simp [extend]
  | succ k ih => simp only [extend, height, ih, zero_max]; omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem extend_Φ (A : Matrix I I K) (k : ℕ) (t : FiniteRootedTree) :
    Φ (extend k t) A = A^k *ᵥ Φ t A := by
  induction k with
  | zero => simp [extend]
  | succ k ih =>
    rw [extend, Φ, Φ, one_mul, ih, pow_succ', Matrix.mulVec_mulVec]

/-- All shallow order conditions survive absolute values. -/
theorem abs_shallow_order {A : Matrix I I K} {b : I → K} {p q : ℕ}
    (ho : HasOrder p A b)
    (gap : ∀ k≤q,b ⬝ᵥ (A^k *ᵥ 1)=(fun i=>|b i|) ⬝ᵥ ((absMatrix A)^k *ᵥ 1))
    (t : FiniteRootedTree) (ht : (t.order : ℕ)≤p) (hh : height t≤q) :
    (t.factorial : K) * ((fun i=>|b i|) ⬝ᵥ Φ t (absMatrix A))=1 := by
  have hb := output_nonnegative A b (by
    simpa only [←walk_eq_power, dotProduct] using gap 0 (Nat.zero_le _))
  have hw := weight_eq_of_zero_gaps A (absMatrix A) b
    (fun i j h => abs_of_nonneg h) t (fun k hk => by
      simpa only [←walk_eq_power, dotProduct] using gap k (hk.trans hh))
  rw [show (fun i=>|b i|)=b from funext fun i=>abs_of_nonneg (hb i), ←hw]
  exact ho t ht

end RKResearch.Certified.ShallowTallPacking
