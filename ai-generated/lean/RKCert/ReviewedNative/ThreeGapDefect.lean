module
public import RKCert.ReviewedNative.TallCancellationSharp

@[expose] public section
namespace RKResearch.Certified.ThreeGapDefect
open RKResearch FiniteRootedTree TallCancellation TallCancellationQuantitative TallCancellationSharp
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem edges_addBush (t : FiniteRootedTree) (n : ℕ) :
    edges (t.addBush n)=edges t+n := by
  induction n with
  | zero => simp [addBush]
  | succ n ih => simp only [addBush, edges, ih]; rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem star_budget (K : R) (g : ℕ → R) (n k : ℕ) :
    depthBudget K g (leaf.addBush (n+1)) k = (n+1:R)*K^n*g (k+1) := by
  induction n with
  | zero => simp [addBush, depthBudget, edges]
  | succ n ih =>
    change depthBudget K g ((leaf.addBush (n+1)) ◂ leaf) k = _
    rw [depthBudget, ih, edges_addBush]
    simp only [edges, zero_add, pow_zero, depthBudget, add_zero, one_mul, Nat.cast_succ, pow_succ]
    ring

def branchTree (n : ℕ) : FiniteRootedTree := leaf ◂ leaf.addBush (n+1)
def pairTree (n : ℕ) : FiniteRootedTree := branchTree n ◂ leaf.addBush (n+1)
def mixTree (n : ℕ) : FiniteRootedTree := (branchTree n).addBush (n+2)
def squareBush (n : ℕ) : FiniteRootedTree := leaf.addBush (2*n+4)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem branch_budget (K : R) (g : ℕ → R) (n : ℕ) :
    paidBudget K g (branchTree n) =
      K^(n+2)*g 0+K^(n+1)*g 1+(n+1:R)*K^n*g 2 := by
  simp only [paidBudget, branchTree, depthBudget, edges, edges_addBush, zero_add, pow_zero,
    mul_zero, one_mul, zero_add, star_budget]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem pair_budget (K : R) (g : ℕ → R) (n : ℕ) :
    paidBudget K g (pairTree n) =
      K^(2*n+4)*g 0+2*K^(2*n+3)*g 1+2*(n+1:R)*K^(2*n+2)*g 2 := by
  simp only [paidBudget, pairTree, branchTree, depthBudget, edges, edges_addBush, zero_add,
    pow_zero, mul_zero, one_mul, zero_add, star_budget]
  rw [show n+1+1+(n+1+1)=2*n+4 by omega]
  simp only [show n+1+1=n+2 by omega, pow_succ, pow_mul]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem bush_budget (K : R) (g : ℕ → R) (n : ℕ) :
    paidBudget K g (squareBush n) =
      K^(2*n+4)*g 0+(2*n+4:R)*K^(2*n+3)*g 1 := by
  unfold paidBudget squareBush
  rw [edges_addBush]
  change K^(0+(2*n+4))*g 0+depthBudget K g (leaf.addBush (2*n+4)) 0=_
  rw [show 2*n+4=(2*n+3)+1 by omega, star_budget]
  push_cast
  ring

def weight (A : Matrix I I R) (b : I → R) (t : FiniteRootedTree) : R := b ⬝ᵥ Φ t A

def difference (A : Matrix I I R) (b : I → R) (t : FiniteRootedTree) : R :=
  weight (absMatrix A) (fun i=>|b i|) t-weight A b t

def squareDefect (A : Matrix I I R) (b : I → R) (n : ℕ) : R :=
  ∑ i,b i*((n+2:R)*(A *ᵥ (A *ᵥ 1)^(n+1)) i-((A *ᵥ 1) i)^(n+2))^2

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem squareDefect_eq (A : Matrix I I R) (b : I → R) (n : ℕ) :
    squareDefect A b n=(n+2:R)^2*weight A b (pairTree n)-
      2*(n+2:R)*weight A b (mixTree n)+weight A b (squareBush n) := by
  simp only [squareDefect, weight, pairTree, mixTree, squareBush, branchTree, Φ_addBush,
    Φ, one_mul, Pi.mul_apply, Pi.one_apply, Pi.pow_apply, dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show 2*n+4=(n+2)+(n+2) by omega,pow_add]
  ring

theorem squareDefect_gap (A : Matrix I I R) (b : I → R) (K : R) (n : ℕ)
    (hK : 0≤K) (hrow : ∀ i, ∑ j, |A i j| ≤ K) :
    squareDefect (absMatrix A) (fun i=>|b i|) n-squareDefect A b n ≤
      (n+2:R)^2*paidBudget K (outputGap A b) (pairTree n)+
        paidBudget K (outputGap A b) (squareBush n) := by
  rw [squareDefect_eq, squareDefect_eq]
  have h1 := (weight_abs_gap A b K hK hrow (pairTree n)).2
  have h2 := (weight_abs_gap A b K hK hrow (mixTree n)).1
  have h3 := (weight_abs_gap A b K hK hrow (squareBush n)).2
  change difference A b (pairTree n)≤_ at h1
  change 0≤difference A b (mixTree n) at h2
  change difference A b (squareBush n)≤_ at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n+2:R))
  have h5 := mul_nonneg (show 0≤2*(n+2:R) by positivity) h2
  unfold difference weight at h4 h5 h3
  unfold weight
  linarith only [h4,h5,h3]

theorem pair_order (n : ℕ) : ((pairTree n).order : ℕ)=2*n+5 := by
  simp only [pairTree, branchTree, FiniteRootedTree.order, order_addBush, PNat.add_coe, PNat.one_coe]
  omega

theorem mix_order (n : ℕ) : ((mixTree n).order : ℕ)=2*n+5 := by
  simp only [mixTree, branchTree, FiniteRootedTree.order, order_addBush, PNat.add_coe, PNat.one_coe]
  omega

theorem bush_order (n : ℕ) : ((squareBush n).order : ℕ)=2*n+5 := by
  simp only [squareBush, order_addBush, FiniteRootedTree.order, PNat.one_coe]
  omega

theorem pair_factorial (n : ℕ) : ((pairTree n).factorial : ℕ)=(2*n+5)*(n+2)^2 := by
  simp only [FiniteRootedTree.factorial, PNat.mul_coe, pairTree, branchTree,
    forestFactorial, forestFactorial_addBush, order_addBush, FiniteRootedTree.order,
    PNat.one_coe, PNat.add_coe]
  ring

theorem mix_factorial (n : ℕ) : ((mixTree n).factorial : ℕ)=(2*n+5)*(n+2) := by
  simp only [FiniteRootedTree.factorial, PNat.mul_coe, mixTree, branchTree,
    forestFactorial, forestFactorial_addBush, order_addBush, FiniteRootedTree.order,
    PNat.one_coe, PNat.add_coe]
  ring

theorem bush_factorial (n : ℕ) : ((squareBush n).factorial : ℕ)=2*n+5 := by
  simp [FiniteRootedTree.factorial, squareBush, forestFactorial_addBush, forestFactorial]
  omega

theorem squareDefect_zero (A : Matrix I I R) (b : I → R) (p n : ℕ)
    (ho : HasOrder p A b) (hp : 2*n+5≤p) : squareDefect A b n=0 := by
  have h1 := ho (pairTree n) (by simpa only [pair_order] using hp)
  have h2 := ho (mixTree n) (by simpa only [mix_order] using hp)
  have h3 := ho (squareBush n) (by simpa only [bush_order] using hp)
  rw [pair_factorial] at h1
  rw [mix_factorial] at h2
  rw [bush_factorial] at h3
  push_cast at h1 h2 h3
  apply mul_left_cancel₀ (show (2*n+5:R)≠0 by positivity)
  rw [squareDefect_eq, mul_zero]
  unfold weight
  calc
    _ = (2*n+5:R)*(n+2:R)^2*(b ⬝ᵥ Φ (pairTree n) A)-
        2*((2*n+5:R)*(n+2:R)*(b ⬝ᵥ Φ (mixTree n) A))+
        (2*n+5:R)*(b ⬝ᵥ Φ (squareBush n) A) := by ring
    _ = 0 := by rw [h1,h2,h3]; ring

/-- Denominator-cleared form of the shallow square bound. Here n+1
is the donor polynomial degree, and the grade paid is 2*n+5. -/
theorem order_square_three_gap (A : Matrix I I R) (b : I → R) (K : R) (p n : ℕ)
    (hK : 0≤K) (hrow : ∀ i, ∑ j, |A i j| ≤ K)
    (ho : HasOrder p A b) (hp : 2*n+5≤p) :
    squareDefect (absMatrix A) (fun i=>|b i|) n ≤
      (n+2:R)^2*(K^(2*n+4)*outputGap A b 0+2*K^(2*n+3)*outputGap A b 1+
        2*(n+1:R)*K^(2*n+2)*outputGap A b 2)+
      (K^(2*n+4)*outputGap A b 0+(2*n+4:R)*K^(2*n+3)*outputGap A b 1) := by
  have h := squareDefect_gap A b K n hK hrow
  rw [squareDefect_zero A b p n ho hp, sub_zero, pair_budget, bush_budget] at h
  exact h

def linearBush (n : ℕ) : FiniteRootedTree := leaf.addBush (n+2)

def linearDefect (A : Matrix I I R) (b : I → R) (n : ℕ) : R :=
  ∑ i,b i*((n+2:R)*(A *ᵥ (A *ᵥ 1)^(n+1)) i-((A *ᵥ 1) i)^(n+2))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem linearDefect_eq (A : Matrix I I R) (b : I → R) (n : ℕ) :
    linearDefect A b n=(n+2:R)*weight A b (branchTree n)-weight A b (linearBush n) := by
  simp only [linearDefect, weight, branchTree, linearBush, Φ_addBush, Φ, one_mul,
    Pi.mul_apply, Pi.one_apply, Pi.pow_apply, dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem linearDefect_zero (A : Matrix I I R) (b : I → R) (p n : ℕ)
    (ho : HasOrder p A b) (hp : n+3≤p) : linearDefect A b n=0 := by
  have h1 := ho (branchTree n) (by
    simp only [branchTree, FiniteRootedTree.order, order_addBush, PNat.add_coe, PNat.one_coe]
    omega)
  have h2 := ho (linearBush n) (by
    simp only [linearBush, order_addBush, FiniteRootedTree.order, PNat.one_coe]
    omega)
  have hf1 : ((branchTree n).factorial : ℕ)=(n+3)*(n+2) := by
    simp only [branchTree, FiniteRootedTree.factorial, PNat.mul_coe, forestFactorial,
      forestFactorial_addBush, order_addBush, FiniteRootedTree.order, PNat.one_coe, PNat.add_coe]
    ring
  have hf2 : ((linearBush n).factorial : ℕ)=n+3 := by
    simp [linearBush, FiniteRootedTree.factorial, forestFactorial_addBush, forestFactorial]
    omega
  rw [hf1] at h1
  rw [hf2] at h2
  push_cast at h1 h2
  apply mul_left_cancel₀ (show (n+3:R)≠0 by positivity)
  rw [linearDefect_eq, mul_zero]
  unfold weight
  calc
    _ = (n+3:R)*(n+2:R)*(b ⬝ᵥ Φ (branchTree n) A)-
        (n+3:R)*(b ⬝ᵥ Φ (linearBush n) A) := by ring
    _ = 0 := by rw [h1,h2]; ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem linear_bush_budget (K : R) (g : ℕ → R) (n : ℕ) :
    paidBudget K g (linearBush n)=K^(n+2)*g 0+(n+2:R)*K^(n+1)*g 1 := by
  simp only [paidBudget, linearBush, edges_addBush, edges, zero_add, star_budget]
  push_cast
  ring

theorem linearDefect_gap (A : Matrix I I R) (b : I → R) (K : R) (n : ℕ)
    (hK : 0≤K) (hrow : ∀ i, ∑ j, |A i j| ≤ K) :
    |linearDefect (absMatrix A) (fun i=>|b i|) n-linearDefect A b n|≤
      (n+2:R)*(K^(n+2)*outputGap A b 0+K^(n+1)*outputGap A b 1+
        (n+1:R)*K^n*outputGap A b 2) := by
  let g := outputGap A b
  have h1 := weight_abs_gap A b K hK hrow (branchTree n)
  have h2 := weight_abs_gap A b K hK hrow (linearBush n)
  rw [branch_budget] at h1
  rw [linear_bush_budget] at h2
  have h3 := mul_le_mul_of_nonneg_left h1.2 (show 0≤(n+2:R) by positivity)
  have h4 := mul_nonneg (show 0≤(n+2:R) by positivity) h1.1
  have h5 : 0≤(n+1:R)*K^(n+2)*g 0 := mul_nonneg
    (mul_nonneg (by positivity) (pow_nonneg hK _)) (outputGap_nonneg A b 0)
  have h6 : 0≤(n+2:R)*((n+1:R)*K^n*g 2) := mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hK _)) (outputGap_nonneg A b 2))
  rw [linearDefect_eq,linearDefect_eq]
  unfold weight
  apply abs_le.mpr
  dsimp only [g] at h5 h6
  constructor
  · linarith only [h4,h2.2,h5,h6]
  · linarith only [h3,h2.1]

theorem order_linear_three_gap (A : Matrix I I R) (b : I → R) (K : R) (p n : ℕ)
    (hK : 0≤K) (hrow : ∀ i, ∑ j, |A i j| ≤ K)
    (ho : HasOrder p A b) (hp : n+3≤p) :
    |linearDefect (absMatrix A) (fun i=>|b i|) n|≤
      (n+2:R)*(K^(n+2)*outputGap A b 0+K^(n+1)*outputGap A b 1+
        (n+1:R)*K^n*outputGap A b 2) := by
  have h := linearDefect_gap A b K n hK hrow
  rw [linearDefect_zero A b p n ho hp,sub_zero] at h
  exact h

end RKResearch.Certified.ThreeGapDefect
