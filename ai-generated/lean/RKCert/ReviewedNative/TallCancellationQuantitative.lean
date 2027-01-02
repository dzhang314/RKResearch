module
public import RKCert.ReviewedNative.TallCancellation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKResearch.Certified.TallCancellationQuantitative
open RKResearch FiniteRootedTree TallCancellation
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def posMatrix (A : Matrix I I R) : Matrix I I R := fun i j => max (A i j) 0

def gap (A : Matrix I I R) (n : ℕ) (i : I) : R :=
  walk (absMatrix A) n i - walk A n i

theorem gap_nonneg (A : Matrix I I R) (n : ℕ) (i : I) : 0 ≤ gap A n i :=
  sub_nonneg.mpr ((le_abs_self _).trans (walk_abs_bound A n i))

omit [Fintype I] [IsStrictOrderedRing R] in
theorem pos_nonneg (A : Matrix I I R) (i j : I) : 0 ≤ posMatrix A i j :=
  le_max_right _ _

omit [Fintype I] in
theorem pos_le_abs (A : Matrix I I R) (i j : I) : posMatrix A i j ≤ |A i j| :=
  max_le (le_abs_self _) (abs_nonneg _)

theorem positive_gap_pair (a x y : R) (h : |x| ≤ y) :
    max a 0 * (y-x) ≤ |a| *y-a*x := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha, abs_of_nonneg ha]
    ring_nf
    rfl
  · have hn : a ≤ 0 := le_of_not_ge ha
    rw [max_eq_right hn, zero_mul, abs_of_nonpos hn]
    have hb : 0 ≤ y+x := by linarith only [neg_abs_le x, h]
    have hc := mul_nonneg (neg_nonneg.mpr hn) hb
    linarith only [hc]

/-- Propagating a negative path through a positive edge cannot remove its
negative sign. The factor of two in the gap is not divided out. -/
theorem gap_transport (A : Matrix I I R) (n : ℕ) (i : I) :
    ∑ j, posMatrix A i j * gap A n j ≤ gap A (n+1) i := by
  simp only [gap, walk, absMatrix]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ => positive_gap_pair _ _ _ (walk_abs_bound A n j)

def gapSum (A : Matrix I I R) (n : ℕ) (i : I) : R :=
  ∑ k ∈ Finset.range (n+1), gap A k i

theorem gapSum_nonneg (A : Matrix I I R) (n : ℕ) (i : I) :
    0 ≤ gapSum A n i := Finset.sum_nonneg fun k _ => gap_nonneg A k i

theorem gap_le_gapSum (A : Matrix I I R) (n k : ℕ) (i : I) (hk : k ≤ n) :
    gap A k i ≤ gapSum A n i := Finset.single_le_sum
      (fun j _ => gap_nonneg A j i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem gapSum_mono (A : Matrix I I R) (i : I) {n m : ℕ} (h : n ≤ m) :
    gapSum A n i ≤ gapSum A m i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (Nat.succ_le_succ h)
  · intro j _ _
    exact gap_nonneg A j i

theorem gapSum_transport (A : Matrix I I R) (n : ℕ) (i : I) :
    ∑ j, posMatrix A i j * gapSum A n j ≤ gapSum A (n+1) i := by
  simp only [gapSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), gap A (k+1) i :=
      Finset.sum_le_sum fun k _ => gap_transport A k i
    _ = _ := by rw [Finset.sum_range_succ' (fun k => gap A k i) (n+1)]; simp [gap, walk]

def edges : FiniteRootedTree → ℕ
  | leaf => 0
  | base ◂ branch => edges base + (edges branch + 1)

theorem edges_order (t : FiniteRootedTree) : edges t+1 = (t.order : ℕ) := by
  induction t with
  | leaf => rfl
  | butcherProduct base branch hb hr =>
    simp only [edges, FiniteRootedTree.order, PNat.add_coe]
    omega

theorem mulVec_abs_bound (A : Matrix I I R) (K L : R)
    (hK : ∀ i, ∑ j, |A i j| ≤ K) (hL : 0 ≤ L)
    (v : I → R) (hv : ∀ j, |v j| ≤ L) (i : I) :
    |(A *ᵥ v) i| ≤ K*L := by
  unfold Matrix.mulVec dotProduct
  calc
    |∑ j, A i j*v j| ≤ ∑ j, |A i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| *L := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |A i j|)*L := (Finset.sum_mul _ _ _).symm
    _ ≤ K*L := mul_le_mul_of_nonneg_right (hK i) hL

theorem phi_abs_bound (A : Matrix I I R) (K : R) (hK : 0 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K) (t : FiniteRootedTree) (i : I) :
    |Φ t A i| ≤ K^(edges t) := by
  induction t generalizing i with
  | leaf => simp [Φ, edges]
  | butcherProduct base branch hb hr =>
    change |Φ base A i * (A *ᵥ Φ branch A) i| ≤ _
    rw [abs_mul, edges, pow_add, pow_succ]
    have h := mulVec_abs_bound A K (K^(edges branch)) hrow (pow_nonneg hK _) (Φ branch A) hr i
    rw [mul_comm (K^(edges branch)) K]
    exact mul_le_mul (hb i) h (abs_nonneg _) (pow_nonneg hK _)

theorem local_row_difference (A : Matrix I I R) (i : I) :
    ∑ j, |A i j-posMatrix A i j| ≤ gap A 1 i := by
  simp only [gap, walk, mul_one, absMatrix]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : 0 ≤ A i j
  · simp [posMatrix, max_eq_left h, abs_of_nonneg h]
  · have hn : A i j ≤ 0 := le_of_not_ge h
    simp only [posMatrix, max_eq_right hn, sub_zero, abs_of_nonpos hn]
    linarith only [hn]

theorem pos_row_bound (A : Matrix I I R) (K : R)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K) (i : I) :
    ∑ j, |posMatrix A i j| ≤ K := by
  apply le_trans _ (hrow i)
  apply Finset.sum_le_sum
  intro j _
  rw [abs_of_nonneg (pos_nonneg A i j)]
  exact pos_le_abs A i j

theorem row_diff_bound (A : Matrix I I R) (L U : R) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (x y : I → R) (n : ℕ) (hx : ∀ j, |x j| ≤ L)
    (hxy : ∀ j, |x j-y j| ≤ U*gapSum A n j) (i : I) :
    |(A *ᵥ x) i-(posMatrix A *ᵥ y) i| ≤
      L*gap A 1 i + U*gapSum A (n+1) i := by
  unfold Matrix.mulVec dotProduct
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |A i j*x j-posMatrix A i j*y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|A i j-posMatrix A i j| * L + posMatrix A i j*(U*gapSum A n j)) := by
      apply Finset.sum_le_sum
      intro j _
      have h : A i j*x j-posMatrix A i j*y j =
          (A i j-posMatrix A i j)*x j+posMatrix A i j*(x j-y j) := by ring
      rw [h]
      calc
        _ ≤ |(A i j-posMatrix A i j)*x j| + |posMatrix A i j*(x j-y j)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (pos_nonneg A i j)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hxy j) (pos_nonneg A i j))
    _ = L*(∑ j, |A i j-posMatrix A i j|) +
          U*(∑ j, posMatrix A i j*gapSum A n j) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro j _; ring)
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (local_row_difference A i) hL)
      (mul_le_mul_of_nonneg_left (gapSum_transport A n i) hU)

/-- Local quantitative clipping bound, compressed to a cumulative tall-gap
budget. Uses only a row-sum bound K ≥ 1 and the height of the tree. -/
theorem phi_clip_bound (A : Matrix I I R) (K : R) (hK : 1 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K) (t : FiniteRootedTree) (i : I) :
    |Φ t A i-Φ t (posMatrix A) i| ≤
      (edges t : R)*K^(edges t)*gapSum A (height t) i := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  induction t generalizing i with
  | leaf => simp [Φ, edges]
  | butcherProduct base branch hb hr =>
    let B := posMatrix A
    let H := height (base ◂ branch)
    let S := gapSum A H i
    let L := K^(edges base)
    let M := K^(edges branch)
    have hS : 0 ≤ S := gapSum_nonneg A H i
    have hL : 0 ≤ L := pow_nonneg hK0 _
    have hM : 0 ≤ M := pow_nonneg hK0 _
    have hH1 : 1 ≤ H := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_right _ _)
    have hHb : height base ≤ H := le_max_left _ _
    have hHr : height branch+1 ≤ H := le_max_right _ _
    have hdb : |Φ base A i-Φ base B i| ≤ (edges base : R)*L*S :=
      (hb i).trans (mul_le_mul_of_nonneg_left (gapSum_mono A i hHb)
        (mul_nonneg (Nat.cast_nonneg _) hL))
    have hpr : |(A *ᵥ Φ branch A) i| ≤ K*M :=
      mulVec_abs_bound A K M hrow hM _ (phi_abs_bound A K hK0 hrow branch) i
    have hpb : |Φ base B i| ≤ L :=
      phi_abs_bound B K hK0 (pos_row_bound A K hrow) base i
    have hdiff : |(A *ᵥ Φ branch A) i-(B *ᵥ Φ branch B) i| ≤
        ((edges branch : R)+1)*K*M*S := by
      have h := row_diff_bound A M ((edges branch : R)*M) hM
        (mul_nonneg (Nat.cast_nonneg _) hM) (Φ branch A) (Φ branch B) (height branch)
        (phi_abs_bound A K hK0 hrow branch) hr i
      calc
        _ ≤ M*gap A 1 i + (edges branch : R)*M*gapSum A (height branch+1) i := h
        _ ≤ M*S + (edges branch : R)*M*S := add_le_add
          (mul_le_mul_of_nonneg_left (gap_le_gapSum A H 1 i hH1) hM)
          (mul_le_mul_of_nonneg_left (gapSum_mono A i hHr) (mul_nonneg (Nat.cast_nonneg _) hM))
        _ = ((edges branch : R)+1)*M*S := by ring
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right hK
            (mul_nonneg (mul_nonneg (show 0 ≤ (edges branch : R)+1 by positivity) hM) hS)
          simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm] using hh
    change |Φ base A i*(A *ᵥ Φ branch A) i - Φ base B i*(B *ᵥ Φ branch B) i| ≤ _
    have he : Φ base A i*(A *ᵥ Φ branch A) i-Φ base B i*(B *ᵥ Φ branch B) i =
        (Φ base A i-Φ base B i)*(A *ᵥ Φ branch A) i+
        Φ base B i*((A *ᵥ Φ branch A) i-(B *ᵥ Φ branch B) i) := by ring
    rw [he]
    calc
      _ ≤ |(Φ base A i-Φ base B i)*(A *ᵥ Φ branch A) i| +
          |Φ base B i*((A *ᵥ Φ branch A) i-(B *ᵥ Φ branch B) i)| := abs_add_le _ _
      _ ≤ ((edges base : R)*L*S)*(K*M) + L*(((edges branch : R)+1)*K*M*S) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hdb hpr (abs_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL) hS))
          (mul_le_mul hpb hdiff (abs_nonneg _) hL)
      _ = _ := by simp only [edges, Nat.cast_add, Nat.cast_one, pow_add, pow_one, L, M, S, H]; ring

def outputGap (A : Matrix I I R) (b : I → R) (n : ℕ) : R :=
  ∑ i, (|b i| *walk (absMatrix A) n i-b i*walk A n i)

def outputBudget (A : Matrix I I R) (b : I → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n+1), outputGap A b k

theorem outputGap_transport (A : Matrix I I R) (b : I → R) (n : ℕ) :
    ∑ i, max (b i) 0 * gap A n i ≤ outputGap A b n :=
  Finset.sum_le_sum fun i _ => positive_gap_pair _ _ _ (walk_abs_bound A n i)

theorem outputGap_nonneg (A : Matrix I I R) (b : I → R) (n : ℕ) :
    0 ≤ outputGap A b n := by
  apply le_trans _ (outputGap_transport A b n)
  exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (gap_nonneg A n i)

theorem outputBudget_transport (A : Matrix I I R) (b : I → R) (n : ℕ) :
    ∑ i, max (b i) 0 * gapSum A n i ≤ outputBudget A b n := by
  simp only [gapSum, outputBudget, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => outputGap_transport A b k

theorem output_row_difference (A : Matrix I I R) (b : I → R) :
    ∑ i, |b i-max (b i) 0| ≤ outputGap A b 0 := by
  simp only [outputGap, walk, mul_one]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 0 ≤ b i
  · simp [max_eq_left h, abs_of_nonneg h]
  · have hn : b i ≤ 0 := le_of_not_ge h
    simp only [max_eq_right hn, sub_zero, abs_of_nonpos hn]
    linarith only [hn]

/-- The elementary weight of the clipped tableau differs by at most
order × K^(order-1) times the cumulative tall gaps through its height. -/
theorem weight_clip_bound (A : Matrix I I R) (b : I → R) (K : R)
    (hK : 1 ≤ K) (hrow : ∀ i, ∑ j, |A i j| ≤ K) (t : FiniteRootedTree) :
    |b ⬝ᵥ Φ t A - (fun i => max (b i) 0) ⬝ᵥ Φ t (posMatrix A)| ≤
      ((edges t : R)+1)*K^(edges t)*outputBudget A b (height t) := by
  let L := K^(edges t)
  let U := (edges t : R)*L
  let D := outputBudget A b (height t)
  have hL : 0 ≤ L := pow_nonneg (zero_le_one.trans hK) _
  have hU : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) hL
  have hzero : outputGap A b 0 ≤ D := Finset.single_le_sum
    (fun k _ => outputGap_nonneg A b k) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  unfold dotProduct
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |b i*Φ t A i-max (b i) 0*Φ t (posMatrix A) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (|b i-max (b i) 0| * L + max (b i) 0*(U*gapSum A (height t) i)) := by
      apply Finset.sum_le_sum
      intro i _
      have h : b i*Φ t A i-max (b i) 0*Φ t (posMatrix A) i =
          (b i-max (b i) 0)*Φ t A i+max (b i) 0*(Φ t A i-Φ t (posMatrix A) i) := by ring
      rw [h]
      calc
        _ ≤ |(b i-max (b i) 0)*Φ t A i| + |max (b i) 0*(Φ t A i-Φ t (posMatrix A) i)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ max (b i) 0 from le_max_right _ _)]
          exact add_le_add (mul_le_mul_of_nonneg_left (phi_abs_bound A K (zero_le_one.trans hK) hrow t i) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (phi_clip_bound A K hK hrow t i) (le_max_right _ _))
    _ = L*(∑ i, |b i-max (b i) 0|) +
          U*(∑ i, max (b i) 0*gapSum A (height t) i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
    _ ≤ L*D+U*D := add_le_add
      (mul_le_mul_of_nonneg_left ((output_row_difference A b).trans hzero) hL)
      (mul_le_mul_of_nonneg_left (outputBudget_transport A b (height t)) hU)
    _ = _ := by simp only [L, U, D]; ring

theorem outputGap_eq_power [DecidableEq I] (A : Matrix I I R) (b : I → R) (n : ℕ) :
    outputGap A b n =
      (fun i => |b i|) ⬝ᵥ ((absMatrix A)^n *ᵥ 1) - b ⬝ᵥ (A^n *ᵥ 1) := by
  simp only [outputGap, dotProduct, Finset.sum_sub_distrib, walk_eq_power]

/-- Quantitative denominator-cleared order-condition defect after clipping. -/
theorem order_clip_defect (p : ℕ) (A : Matrix I I R) (b : I → R) (K : R)
    (hK : 1 ≤ K) (hrow : ∀ i, ∑ j, |A i j| ≤ K) (ho : HasOrder p A b)
    (t : FiniteRootedTree) (ht : t.order ≤ p) :
    |(t.factorial : R)*((fun i => max (b i) 0) ⬝ᵥ Φ t (posMatrix A))-1| ≤
      (t.factorial : R)*((edges t : R)+1)*K^(edges t)*outputBudget A b (height t) := by
  have he : |(t.factorial : R)*((fun i => max (b i) 0) ⬝ᵥ Φ t (posMatrix A))-1| =
      (t.factorial : R)*|b ⬝ᵥ Φ t A-(fun i => max (b i) 0) ⬝ᵥ Φ t (posMatrix A)| := by
    rw [← ho t ht, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
  rw [he]
  have h := mul_le_mul_of_nonneg_left (weight_clip_bound A b K hK hrow t) (show 0 ≤ (t.factorial : R) from Nat.cast_nonneg _)
  simpa only [mul_assoc] using h

end RKResearch.Certified.TallCancellationQuantitative
