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

omit [IsStrictOrderedRing R] in
theorem outputGap_eq_power [DecidableEq I] (A : Matrix I I R) (b : I → R) (n : ℕ) :
    outputGap A b n =
      (fun i => |b i|) ⬝ᵥ ((absMatrix A)^n *ᵥ 1) - b ⬝ᵥ (A^n *ᵥ 1) := by
  simp only [outputGap, dotProduct, Finset.sum_sub_distrib, walk_eq_power]

end RKResearch.Certified.TallCancellationQuantitative

namespace RKResearch.Certified.TallCancellationSharp
open RKResearch FiniteRootedTree TallCancellation TallCancellationQuantitative
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Sum over nonroot vertices: each depth d pays g(k+d), times K
to the number of edges outside the root-to-vertex path. -/
def depthBudget (K : R) (g : ℕ → R) : FiniteRootedTree → ℕ → R
  | leaf, _ => 0
  | base ◂ branch, k =>
      K^(edges branch+1)*depthBudget K g base k +
      K^(edges base)*(K^(edges branch)*g (k+1)+depthBudget K g branch (k+1))

theorem depthBudget_transport (K : R) (hK : 0 ≤ K)
    (u : I → R) (g : I → ℕ → R) (G : ℕ → R)
    (hg : ∀ k, ∑ i,u i*g i k ≤ G k)
    (t : FiniteRootedTree) (k : ℕ) :
    ∑ i,u i*depthBudget K (g i) t k ≤ depthBudget K G t k := by
  induction t generalizing k with
  | leaf => simp [depthBudget]
  | butcherProduct base branch hb hr =>
    simp only [depthBudget]
    have he : (∑ i,u i*(K^(edges branch+1)*depthBudget K (g i) base k +
        K^(edges base)*(K^(edges branch)*g i (k+1)+depthBudget K (g i) branch (k+1)))) =
        K^(edges branch+1)*(∑ i,u i*depthBudget K (g i) base k) +
        K^(edges base)*(K^(edges branch)*(∑ i,u i*g i (k+1)) +
          ∑ i,u i*depthBudget K (g i) branch (k+1)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb k) (pow_nonneg hK _))
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hg (k+1)) (pow_nonneg hK _)) (hr (k+1)))
        (pow_nonneg hK _))

/-- Generic two-product triangle inequality with the factor two retained,
so no division is required. -/
theorem twice_product_diff (a b c d : R) :
    2*|a*b-c*d| ≤ (2*|a-c|)*|b| + |c| *(2*|b-d|) := by
  have he : a*b-c*d=(a-c)*b+c*(b-d) := by ring
  rw [he]
  calc
    _ ≤ 2*(|(a-c)*b|+|c*(b-d)|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ = _ := by rw [abs_mul, abs_mul]; ring

theorem twice_clip_pair (a : R) : 2*|a-max a 0|=|a|-a := by
  by_cases h : 0 ≤ a
  · simp [max_eq_left h, abs_of_nonneg h]
  · have hn : a ≤ 0 := le_of_not_ge h
    rw [max_eq_right hn, sub_zero, abs_of_nonpos hn]
    ring

theorem twice_abs_clip_pair (a : R) : 2*|(|a|)-max a 0|=|a|-a := by
  by_cases h : 0 ≤ a
  · simp [max_eq_left h, abs_of_nonneg h]
  · have hn : a ≤ 0 := le_of_not_ge h
    rw [max_eq_right hn, sub_zero, abs_of_nonneg (abs_nonneg _), abs_of_nonpos hn]
    ring

/-- Shared row estimate for a signed or absolute tableau, against its
positive part. -/
theorem twice_dot_diff (u v x y : I → R) (L : R) (g : I → R)
    (hv : ∀ i, 0 ≤ v i) (hx : ∀ i, |x i| ≤ L)
    (hy : ∀ i, 2*|x i-y i| ≤ g i) :
    2*|u ⬝ᵥ x-v ⬝ᵥ y| ≤
      L*(∑ i,2*|u i-v i|) + ∑ i,v i*g i := by
  unfold dotProduct
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ 2*(∑ i, |u i*x i-v i*y i|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ i,2*|u i*x i-v i*y i| := Finset.mul_sum _ _ _
    _ ≤ ∑ i,(L*(2*|u i-v i|)+v i*g i) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := twice_product_diff (u i) (x i) (v i) (y i)
      rw [abs_of_nonneg (hv i)] at hb
      apply hb.trans
      rw [mul_comm L (2*|u i-v i|)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx i) (by positivity))
        (mul_le_mul_of_nonneg_left (hy i) (hv i))
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem depthBudget_shift (K : R) (g : ℕ → R) (t : FiniteRootedTree) (k : ℕ) :
    depthBudget K (fun j => g (j+1)) t k = depthBudget K g t (k+1) := by
  induction t generalizing k with
  | leaf => rfl
  | butcherProduct base branch hb hr => simp only [depthBudget, hb, hr]

theorem phi_depth_bound (A X : Matrix I I R) (K : R) (hK : 0 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K)
    (hX : ∀ i j, |X i j| ≤ |A i j|)
    (hd : ∀ i j, 2*|X i j-posMatrix A i j| ≤ |A i j|-A i j)
    (t : FiniteRootedTree) (i : I) :
    2*|Φ t X i-Φ t (posMatrix A) i| ≤ depthBudget K (fun k => gap A k i) t 0 := by
  let B := posMatrix A
  have hrowX : ∀ i, ∑ j, |X i j| ≤ K := fun i =>
    (Finset.sum_le_sum fun j _ => hX i j).trans (hrow i)
  induction t generalizing i with
  | leaf => simp [Φ, depthBudget]
  | butcherProduct base branch hb hr =>
    let L := K^(edges base)
    let M := K^(edges branch)
    let g := fun k => gap A k i
    have hL : 0 ≤ L := pow_nonneg hK _
    have hM : 0 ≤ M := pow_nonneg hK _
    have hdb : 2*|Φ base X i-Φ base B i| ≤ depthBudget K g base 0 := hb i
    have hpr : |(X *ᵥ Φ branch X) i| ≤ K*M :=
      mulVec_abs_bound X K M hrowX hM _ (phi_abs_bound X K hK hrowX branch) i
    have hpb : |Φ base B i| ≤ L :=
      phi_abs_bound B K hK (pos_row_bound A K hrow) base i
    have hdiff : 2*|(X *ᵥ Φ branch X) i-(B *ᵥ Φ branch B) i| ≤
        M*g 1+depthBudget K g branch 1 := by
      have h := twice_dot_diff (X i) (B i) (Φ branch X) (Φ branch B) M
        (fun j => depthBudget K (fun k=>gap A k j) branch 0)
        (pos_nonneg A i) (phi_abs_bound X K hK hrowX branch) hr
      have h1 : ∑ j,2*|X i j-B i j| ≤ g 1 := by
        simp only [g, gap, walk, absMatrix, mul_one, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun j _ => hd i j
      have h2 := depthBudget_transport K hK (B i) (fun j k=>gap A k j)
        (fun k=>g (k+1)) (fun k=>gap_transport A k i) branch 0
      rw [depthBudget_shift] at h2
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hM) h2)
    change 2*|Φ base X i*(X *ᵥ Φ branch X) i-Φ base B i*(B *ᵥ Φ branch B) i| ≤ _
    calc
      _ ≤ (2*|Φ base X i-Φ base B i|)*|(X *ᵥ Φ branch X) i| +
          |Φ base B i| *(2*|(X *ᵥ Φ branch X) i-(B *ᵥ Φ branch B) i|) :=
        twice_product_diff _ _ _ _
      _ ≤ depthBudget K g base 0*(K*M) + L*(M*g 1+depthBudget K g branch 1) := by
        exact add_le_add (mul_le_mul hdb hpr (abs_nonneg _) ((by positivity : 0 ≤ 2*|Φ base X i-Φ base B i|).trans hdb))
          (mul_le_mul hpb hdiff (by positivity) hL)
      _ = _ := by simp only [depthBudget, pow_succ, L, M, g]; ring

def paidBudget (K : R) (g : ℕ → R) (t : FiniteRootedTree) : R :=
  K^(edges t)*g 0 + depthBudget K g t 0

/-- Full sharp weighted-depth estimate, simultaneously for the signed
and absolute tableaux. -/
theorem weight_depth_bound (A X : Matrix I I R) (b u : I → R) (K : R) (hK : 0 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K)
    (hX : ∀ i j, |X i j| ≤ |A i j|)
    (hd : ∀ i j, 2*|X i j-posMatrix A i j| ≤ |A i j|-A i j)
    (hu : ∀ i, 2*|u i-max (b i) 0| ≤ |b i|-b i)
    (t : FiniteRootedTree) :
    2*|u ⬝ᵥ Φ t X-(fun i=>max (b i) 0) ⬝ᵥ Φ t (posMatrix A)| ≤
      paidBudget K (outputGap A b) t := by
  let L := K^(edges t)
  have hrowX : ∀ i, ∑ j, |X i j| ≤ K := fun i =>
    (Finset.sum_le_sum fun j _ => hX i j).trans (hrow i)
  have h := twice_dot_diff u (fun i=>max (b i) 0) (Φ t X) (Φ t (posMatrix A)) L
    (fun j=>depthBudget K (fun k=>gap A k j) t 0)
    (fun _=>le_max_right _ _) (phi_abs_bound X K hK hrowX t)
    (phi_depth_bound A X K hK hrow hX hd t)
  have h1 : ∑ i,2*|u i-max (b i) 0| ≤ outputGap A b 0 := by
    simp only [outputGap, walk, mul_one]
    exact Finset.sum_le_sum fun i _=>hu i
  have h2 := depthBudget_transport K hK (fun i=>max (b i) 0)
    (fun i k=>gap A k i) (outputGap A b) (outputGap_transport A b) t 0
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (pow_nonneg hK _)) h2)

theorem signed_clip_depth_bound (A : Matrix I I R) (b : I → R) (K : R) (hK : 0 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K) (t : FiniteRootedTree) :
    2*|b ⬝ᵥ Φ t A-(fun i=>max (b i) 0) ⬝ᵥ Φ t (posMatrix A)| ≤
      paidBudget K (outputGap A b) t :=
  weight_depth_bound A A b b K hK hrow (fun _ _=>le_rfl)
    (fun i j=>(twice_clip_pair (A i j)).le) (fun i=>(twice_clip_pair (b i)).le) t

theorem absolute_clip_depth_bound (A : Matrix I I R) (b : I → R) (K : R) (hK : 0 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K) (t : FiniteRootedTree) :
    2*|(fun i=>|b i|) ⬝ᵥ Φ t (absMatrix A)-(fun i=>max (b i) 0) ⬝ᵥ Φ t (posMatrix A)| ≤
      paidBudget K (outputGap A b) t :=
  weight_depth_bound A (absMatrix A) b (fun i=>|b i|) K hK hrow
    (fun i j=>by simp [absMatrix])
    (fun i j=>(twice_abs_clip_pair (A i j)).le) (fun i=>(twice_abs_clip_pair (b i)).le) t

theorem signed_absolute_depth_bound (A : Matrix I I R) (b : I → R) (K : R) (hK : 0 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K) (t : FiniteRootedTree) :
    |(fun i=>|b i|) ⬝ᵥ Φ t (absMatrix A)-b ⬝ᵥ Φ t A| ≤ paidBudget K (outputGap A b) t := by
  let w := (fun i=>max (b i) 0) ⬝ᵥ Φ t (posMatrix A)
  let x := (fun i=>|b i|) ⬝ᵥ Φ t (absMatrix A)
  let y := b ⬝ᵥ Φ t A
  have h1 : 2*|x-w| ≤ paidBudget K (outputGap A b) t :=
    absolute_clip_depth_bound A b K hK hrow t
  have h2 : 2*|y-w| ≤ paidBudget K (outputGap A b) t :=
    signed_clip_depth_bound A b K hK hrow t
  have ht : |x-y| ≤ |x-w|+|y-w| := by
    rw [show x-y=(x-w)+(w-y) by ring]
    simpa only [abs_sub_comm w y] using abs_add_le (x-w) (w-y)
  change |x-y| ≤ _
  linarith only [h1,h2,ht]

theorem phi_abs_dominates (A : Matrix I I R) (t : FiniteRootedTree) (i : I) :
    |Φ t A i| ≤ Φ t (absMatrix A) i := by
  induction t generalizing i with
  | leaf => simp
  | butcherProduct base branch hb hr =>
    change |Φ base A i*(A *ᵥ Φ branch A) i| ≤
      Φ base (absMatrix A) i*((absMatrix A) *ᵥ Φ branch (absMatrix A)) i
    have h : |(A *ᵥ Φ branch A) i| ≤ ((absMatrix A) *ᵥ Φ branch (absMatrix A)) i := by
      unfold Matrix.mulVec dotProduct
      calc
        _ ≤ ∑ j, |A i j*Φ branch A j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul (hb i) h (abs_nonneg _) ((abs_nonneg _).trans (hb i))

theorem weight_abs_dominates (A : Matrix I I R) (b : I → R) (t : FiniteRootedTree) :
    |b ⬝ᵥ Φ t A| ≤ (fun i=>|b i|) ⬝ᵥ Φ t (absMatrix A) := by
  unfold dotProduct
  calc
    _ ≤ ∑ i, |b i*Φ t A i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (phi_abs_dominates A t i) (abs_nonneg _)

/-- The absolute-tableau gap is nonnegative and has the full sharp
depth-dependent bound. -/
theorem weight_abs_gap (A : Matrix I I R) (b : I → R) (K : R) (hK : 0 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K) (t : FiniteRootedTree) :
    0 ≤ (fun i=>|b i|) ⬝ᵥ Φ t (absMatrix A)-b ⬝ᵥ Φ t A ∧
      (fun i=>|b i|) ⬝ᵥ Φ t (absMatrix A)-b ⬝ᵥ Φ t A ≤
        paidBudget K (outputGap A b) t := by
  have h := sub_nonneg.mpr ((le_abs_self _).trans (weight_abs_dominates A b t))
  exact ⟨h, (le_abs_self _).trans (signed_absolute_depth_bound A b K hK hrow t)⟩


/-- A uniform majorant of the sharp budget; the old cumulative bounds
are special cases instead of separate tree inductions. -/
theorem depthBudget_uniform (K S : R) (hK : 1 ≤ K) (hS : 0 ≤ S)
    (g : ℕ → R) (t : FiniteRootedTree) (k : ℕ)
    (hg : ∀ j≤height t, g (k+j) ≤ S) :
    depthBudget K g t k ≤ (edges t : R)*K^(edges t)*S := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  induction t generalizing k with
  | leaf => simp [depthBudget, edges]
  | butcherProduct base branch hb hr =>
    have hgb : ∀ j≤height base, g (k+j) ≤ S := fun j hj =>
      hg j (hj.trans (le_max_left _ _))
    have hgr : ∀ j≤height branch, g (k+1+j) ≤ S := by
      intro j hj
      rw [show k+1+j=k+(j+1) by omega]
      exact hg (j+1) ((Nat.succ_le_succ hj).trans (le_max_right _ _))
    have h1 : g (k+1) ≤ S := hg 1 ((Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_right _ _))
    have hKS : S ≤ K*S := by simpa using mul_le_mul_of_nonneg_right hK hS
    have hKS' : K^(edges branch)*S ≤ K^(edges branch+1)*S := by
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hKS (pow_nonneg hK0 _)
    simp only [depthBudget]
    calc
      _ ≤ K^(edges branch+1)*((edges base : R)*K^(edges base)*S) +
          K^(edges base)*(K^(edges branch+1)*S+(edges branch : R)*K^(edges branch)*S) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hb k hgb) (pow_nonneg hK0 _))
          (mul_le_mul_of_nonneg_left
            (add_le_add ((mul_le_mul_of_nonneg_left h1 (pow_nonneg hK0 _)).trans hKS') (hr (k+1) hgr))
            (pow_nonneg hK0 _))
      _ ≤ K^(edges branch+1)*((edges base : R)*K^(edges base)*S) +
          K^(edges base)*(K^(edges branch+1)*S+(edges branch : R)*(K^(edges branch+1)*S)) := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hK0 _)
        apply add_le_add_right
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hKS' (Nat.cast_nonneg _)
      _ = _ := by simp only [edges, Nat.cast_add, Nat.cast_one, pow_add, pow_one]; ring

end RKResearch.Certified.TallCancellationSharp

namespace RKResearch.Certified.TallCancellationQuantitative
open RKResearch FiniteRootedTree TallCancellation TallCancellationSharp
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
theorem row_diff_bound (A : Matrix I I R) (L U : R) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (x y : I → R) (n : ℕ) (hx : ∀ j, |x j| ≤ L)
    (hxy : ∀ j, |x j-y j| ≤ U*gapSum A n j) (i : I) :
    |(A *ᵥ x) i-(posMatrix A *ᵥ y) i| ≤
      L*gap A 1 i + U*gapSum A (n+1) i := by
  have h := twice_dot_diff (A i) (posMatrix A i) x y L (fun j=>2*U*gapSum A n j)
    (pos_nonneg A i) hx (fun j=>by
      have hh := mul_le_mul_of_nonneg_left (hxy j) (show (0:R)≤2 by positivity)
      simpa only [mul_assoc] using hh)
  have h1 : (∑ j, 2*|A i j-posMatrix A i j|) ≤ 2*gap A 1 i := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (local_row_difference A i) (by positivity)
  have h2 : (∑ j, posMatrix A i j*(2*U*gapSum A n j)) ≤ 2*U*gapSum A (n+1) i := by
    calc
      _ = 2*U*(∑ j,posMatrix A i j*gapSum A n j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gapSum_transport A n i) (by positivity)
  have hc := h.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hL) h2)
  change 2*|(A *ᵥ x) i-(posMatrix A *ᵥ y) i| ≤ _ at hc
  linarith only [hc]

/-- Local quantitative clipping bound, compressed to a cumulative tall-gap
budget. Uses only a row-sum bound K ≥ 1 and the height of the tree. -/
theorem phi_clip_bound (A : Matrix I I R) (K : R) (hK : 1 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K) (t : FiniteRootedTree) (i : I) :
    |Φ t A i-Φ t (posMatrix A) i| ≤
      (edges t : R)*K^(edges t)*gapSum A (height t) i := by
  have h := phi_depth_bound A A K (zero_le_one.trans hK) hrow
    (fun _ _=>le_rfl) (fun i j=>(twice_clip_pair (A i j)).le) t i
  have hb := depthBudget_uniform K (gapSum A (height t) i) hK
    (gapSum_nonneg A _ _) (fun k=>gap A k i) t 0
    (fun j hj=>by simpa using gap_le_gapSum A (height t) j i hj)
  linarith only [h,hb,abs_nonneg (Φ t A i-Φ t (posMatrix A) i)]

/-- The elementary weight of the clipped tableau differs by at most
order × K^(order-1) times the cumulative tall gaps through its height. -/
theorem weight_clip_bound (A : Matrix I I R) (b : I → R) (K : R)
    (hK : 1 ≤ K) (hrow : ∀ i, ∑ j, |A i j| ≤ K) (t : FiniteRootedTree) :
    |b ⬝ᵥ Φ t A - (fun i => max (b i) 0) ⬝ᵥ Φ t (posMatrix A)| ≤
      ((edges t : R)+1)*K^(edges t)*outputBudget A b (height t) := by
  let D := outputBudget A b (height t)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _=>outputGap_nonneg A b j
  have hd : ∀ j≤height t, outputGap A b j ≤ D := fun j hj=>
    Finset.single_le_sum (fun k _=>outputGap_nonneg A b k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h := signed_clip_depth_bound A b K (zero_le_one.trans hK) hrow t
  have hb := depthBudget_uniform K D hK hD (outputGap A b) t 0
    (fun j hj=>by simpa using hd j hj)
  have h0 := mul_le_mul_of_nonneg_left (hd 0 (Nat.zero_le _)) (pow_nonneg (zero_le_one.trans hK) (edges t))
  have hc : paidBudget K (outputGap A b) t ≤ ((edges t : R)+1)*K^(edges t)*D := by
    unfold paidBudget
    calc
      _ ≤ K^(edges t)*D+(edges t : R)*K^(edges t)*D := add_le_add h0 hb
      _ = _ := by ring
  have he := h.trans hc
  linarith only [he, abs_nonneg (b ⬝ᵥ Φ t A-(fun i=>max (b i) 0) ⬝ᵥ Φ t (posMatrix A))]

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
