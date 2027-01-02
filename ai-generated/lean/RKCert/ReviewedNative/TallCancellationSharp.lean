module
public import RKCert.ReviewedNative.TallCancellationQuantitative

@[expose] public section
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

end RKResearch.Certified.TallCancellationSharp
