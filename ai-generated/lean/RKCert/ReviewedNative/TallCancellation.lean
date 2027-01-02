module
public import RKResearch.OrderConditions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section
namespace RKResearch.Certified.TallCancellation
open RKResearch FiniteRootedTree
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def absMatrix (A : Matrix I I R) : Matrix I I R := fun i j => |A i j|

def walk (A : Matrix I I R) : ℕ → I → R
  | 0, _ => 1
  | n+1, i => ∑ j, A i j * walk A n j

def height : FiniteRootedTree → ℕ
  | leaf => 0
  | base ◂ branch => max (height base) (height branch+1)

theorem height_lt_order (t : FiniteRootedTree) : height t < (t.order : ℕ) := by
  induction t with
  | leaf => simp [height]
  | butcherProduct base branch ihb ihbr =>
    have hb := base.order.pos
    have hr := branch.order.pos
    simp only [height, FiniteRootedTree.order, PNat.add_coe]
    omega

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem walk_eq_power [DecidableEq I] (A : Matrix I I R) (n : ℕ) :
    walk A n = A^n *ᵥ 1 := by
  induction n with
  | zero => simp [walk, Matrix.one_mulVec]; rfl
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    rfl

theorem walk_abs_bound (A : Matrix I I R) (n : ℕ) (i : I) :
    |walk A n i| ≤ walk (absMatrix A) n i := by
  induction n generalizing i with
  | zero => simp [walk]
  | succ n ih =>
    simp only [walk]
    calc
      |∑ j,A i j*walk A n j| ≤ ∑ j,|A i j*walk A n j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)

theorem eq_of_sum_eq (u v : I → R) (hle : ∀ i,u i≤v i)
    (h : ∑ i,u i=∑ i,v i) (i : I) : u i=v i := by
  classical
  have hz : ∑ j,(v j-u j)=0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  have hn : ∀ j ∈ Finset.univ,0≤v j-u j := fun j _ => sub_nonneg.mpr (hle j)
  have hh := Finset.single_le_sum hn (Finset.mem_univ i)
  rw [hz] at hh
  exact le_antisymm (hle i) (sub_nonpos.mp hh)

theorem row_nonnegative (A : Matrix I I R) (i : I)
    (h : walk A 1 i=walk (absMatrix A) 1 i) : ∀ j,0≤A i j := by
  simp only [walk, mul_one, absMatrix] at h
  intro j
  exact abs_eq_self.mp (eq_of_sum_eq (fun j => A i j) (fun j => |A i j|) (fun _ => le_abs_self _) h j).symm

theorem child_walk_eq (A : Matrix I I R) (i j : I) (n : ℕ)
    (hn : ∀ k,0≤A i k) (hij : A i j≠0)
    (h : walk A (n+1) i=walk (absMatrix A) (n+1) i) :
    walk A n j=walk (absMatrix A) n j := by
  simp only [walk, absMatrix, abs_of_nonneg (hn _)] at h
  apply mul_left_cancel₀ hij
  apply eq_of_sum_eq (fun k => A i k * walk A n k)
    (fun k => A i k * walk (absMatrix A) n k) _ _ j
  · intro k
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (walk_abs_bound A n k)) (hn k)
  · simpa only [walk, absMatrix, abs_of_nonneg (hn _)] using h

/-- Any replacement agreeing on nonnegative entries leaves a weight vector
unchanged on a stage where all the necessary local path gaps vanish. -/
theorem local_weight_eq (A B : Matrix I I R)
    (hB : ∀ i j,0≤A i j → B i j=A i j)
    (t : FiniteRootedTree) (i : I)
    (h : ∀ k≤height t,walk A k i=walk (absMatrix A) k i) :
    Φ t A i=Φ t B i := by
  induction t generalizing i with
  | leaf => rfl
  | butcherProduct base branch ihb ihbr =>
    have hrow := row_nonnegative A i (h 1 (by
      simp only [height]
      exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)))
    change Φ base A i * (A *ᵥ Φ branch A) i =
      Φ base B i * (B *ᵥ Φ branch B) i
    rw [ihb i (fun k hk => h k (hk.trans (le_max_left _ _)))]
    congr 1
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    change A i j * Φ branch A j = B i j * Φ branch B j
    rw [hB i j (hrow j)]
    by_cases hx : A i j=0
    · simp [hx]
    · rw [ihbr j (fun k hk => child_walk_eq A i j k hrow hx
        (h (k+1) ((Nat.succ_le_succ hk).trans (le_max_right _ _))))]

theorem output_nonnegative (A : Matrix I I R) (b : I → R)
    (h : ∑ i,b i * walk A 0 i=∑ i,|b i| *walk (absMatrix A) 0 i) :
    ∀ i,0≤b i := by
  simp only [walk, mul_one] at h
  intro i
  exact abs_eq_self.mp (eq_of_sum_eq b (fun i => |b i|) (fun _ => le_abs_self _) h i).symm

theorem output_walk_eq (A : Matrix I I R) (b : I → R) (n : ℕ)
    (hb : ∀ i,0≤b i)
    (h : ∑ i,b i * walk A n i=∑ i,|b i| *walk (absMatrix A) n i)
    (i : I) (hi : b i≠0) :
    walk A n i=walk (absMatrix A) n i := by
  apply mul_left_cancel₀ hi
  apply eq_of_sum_eq (fun i=>b i*walk A n i)
    (fun i=>b i*walk (absMatrix A) n i) _ _ i
  · intro j
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (walk_abs_bound A n j)) (hb j)
  · simpa only [abs_of_nonneg (hb _)] using h

theorem weight_eq_of_zero_gaps (A B : Matrix I I R) (b : I → R)
    (hB : ∀ i j,0≤A i j → B i j=A i j)
    (t : FiniteRootedTree)
    (h : ∀ k≤height t,∑ i,b i * walk A k i=∑ i,|b i| *walk (absMatrix A) k i) :
    b ⬝ᵥ Φ t A=b ⬝ᵥ Φ t B := by
  have hb := output_nonnegative A b (h 0 (Nat.zero_le _))
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : b i = 0
  · simp [hi]
  · rw [local_weight_eq A B hB t i
      (fun k hk => output_walk_eq A b k hb (h k hk) i hi)]

theorem clip_preserves_weight (A : Matrix I I R) (b : I → R)
    (t : FiniteRootedTree)
    (h : ∀ k≤height t,∑ i,b i * walk A k i=∑ i,|b i| *walk (absMatrix A) k i) :
    b ⬝ᵥ Φ t A=(fun i=>max (b i) 0) ⬝ᵥ Φ t (fun i j=>max (A i j) 0) := by
  have hb := output_nonnegative A b (h 0 (Nat.zero_le _))
  have hbb : (fun i=>max (b i) 0)=b := funext fun i=>max_eq_left (hb i)
  rw [hbb]
  exact weight_eq_of_zero_gaps A _ b (fun _ _ hi=>max_eq_left hi) t h

/-- The full order is preserved by clipping, if the paid tall-tree
weights have no absolute path cancellation. -/
theorem clip_preserves_order [DecidableEq I] (p : ℕ) (A : Matrix I I R) (b : I → R)
    (ho : HasOrder p A b)
    (h : ∀ k<p,b ⬝ᵥ (A^k *ᵥ 1) = (fun i=>|b i|) ⬝ᵥ ((absMatrix A)^k *ᵥ 1)) :
    HasOrder p (fun i j=>max (A i j) 0) (fun i=>max (b i) 0) := by
  intro t ht
  have hw := clip_preserves_weight A b t (fun k hk => by
    have hkp : k<p := lt_of_lt_of_le (lt_of_le_of_lt hk (height_lt_order t)) ht
    have he := h k hkp
    simp only [← walk_eq_power, dotProduct] at he
    exact he)
  rw [← hw]
  exact ho t ht

omit [Fintype I] [IsStrictOrderedRing R] in
theorem clip_preserves_zero_entries (A : Matrix I I R) (i j : I)
    (h : A i j=0) : max (A i j) 0=0 := by simp [h]

/-- A nonzero common diagonal is positive if the initial and first-step
path gaps vanish and the output is nonzero. -/
theorem common_diagonal_positive (A : Matrix I I R) (b : I → R) (g : R)
    (hg : g≠0) (hd : ∀ i,A i i=g)
    (hb : ∃ i,b i≠0)
    (h : ∀ k≤1,∑ i,b i * walk A k i=∑ i,|b i| * walk (absMatrix A) k i) :
    0<g := by
  obtain ⟨i,hi⟩ := hb
  have hbp := output_nonnegative A b (h 0 (by decide))
  have hr := row_nonnegative A i (output_walk_eq A b 1 hbp (h 1 le_rfl) i hi) i
  rw [hd i] at hr
  exact lt_of_le_of_ne hr (Ne.symm hg)

end RKResearch.Certified.TallCancellation
