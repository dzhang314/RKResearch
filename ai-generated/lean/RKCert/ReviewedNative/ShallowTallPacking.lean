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

/-- The extra factorial factor is independent of the shape of a tree. -/
def extensionFactor (k n : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | k+1 => (k+n+1)*extensionFactor k n

theorem extend_factorial (k : ℕ) (t : FiniteRootedTree) :
    ((extend k t).factorial : ℕ) =
      extensionFactor k (t.order : ℕ)*(t.factorial : ℕ) := by
  induction k with
  | zero => simp [extend,extensionFactor]
  | succ k ih =>
    change ((leaf ◂ extend k t).factorial : ℕ) = _
    have step : ((leaf ◂ extend k t).factorial : ℕ) =
        (1+((extend k t).order : ℕ))*((extend k t).factorial : ℕ) := by
      simp only [FiniteRootedTree.factorial, PNat.mul_coe, FiniteRootedTree.order,
        PNat.add_coe, PNat.one_coe, forestFactorial, one_mul]
    rw [step,extend_order,ih,extensionFactor]
    ring

theorem extensionFactor_pos (k n : ℕ) : 0 < extensionFactor k n := by
  induction k with
  | zero => simp [extensionFactor]
  | succ k ih =>
    rw [extensionFactor]
    exact Nat.mul_pos (by omega) ih

theorem height_addBush_le (t : FiniteRootedTree) (n : ℕ) :
    height (t.addBush n) ≤ max (height t) 1 := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    change max (height (t.addBush n)) 1 ≤ _
    exact max_le ih (le_max_right _ _)

theorem square_trees_height (n : ℕ) :
    height (pairTree n) ≤ 2 ∧ height (mixTree n) ≤ 2 ∧ height (squareBush n) ≤ 2 := by
  have h (j : ℕ) : height (leaf.addBush j) ≤ 1 := by
    simpa only [height,zero_max] using height_addBush_le leaf j
  have b : height (branchTree n) ≤ 2 := by
    unfold branchTree
    simp only [height,zero_max]
    have h' := h (n+1)
    omega
  constructor
  · unfold pairTree
    simp only [height]
    have h' := h (n+1)
    omega
  constructor
  · unfold mixTree
    exact (height_addBush_le _ _).trans (max_le b (by decide))
  · exact (h _).trans (by decide)

/-- Depth-k weighted square vanishes using only the three shallow
order conditions, not the full order of the absolute tableau. -/
theorem prefixed_square_zero {B : Matrix I I K} {u : I → K} {p q k n : ℕ}
    (ho : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ p → height t ≤ q →
      (t.factorial : K)*(u ⬝ᵥ Φ t B)=1)
    (hp : k+2*n+5 ≤ p) (hq : k+2 ≤ q) :
    squareDefect B (u ᵥ* B^k) n = 0 := by
  have hH := square_trees_height n
  have h1 := ho (extend k (pairTree n)) (by rw [extend_order,pair_order]; omega)
    (by rw [extend_height]; omega)
  have h2 := ho (extend k (mixTree n)) (by rw [extend_order,mix_order]; omega)
    (by rw [extend_height]; omega)
  have h3 := ho (extend k (squareBush n)) (by rw [extend_order,bush_order]; omega)
    (by rw [extend_height]; omega)
  rw [extend_factorial,pair_order,pair_factorial,extend_Φ,Matrix.dotProduct_mulVec] at h1
  rw [extend_factorial,mix_order,mix_factorial,extend_Φ,Matrix.dotProduct_mulVec] at h2
  rw [extend_factorial,bush_order,bush_factorial,extend_Φ,Matrix.dotProduct_mulVec] at h3
  push_cast at h1 h2 h3
  have hF : 0 < (extensionFactor k (2*n+5) : K) := by exact_mod_cast extensionFactor_pos k (2*n+5)
  have hP : 0 < (extensionFactor k (2*n+5) : K)*(2*n+5:K) := by positivity
  apply mul_left_cancel₀ hP.ne'
  rw [squareDefect_eq,mul_zero]
  unfold weight
  calc
    _ = (extensionFactor k (2*n+5):K)*(2*n+5:K)*(n+2:K)^2*((u ᵥ* B^k) ⬝ᵥ Φ (pairTree n) B) -
        2*((extensionFactor k (2*n+5):K)*(2*n+5:K)*(n+2:K)*((u ᵥ* B^k) ⬝ᵥ Φ (mixTree n) B)) +
        (extensionFactor k (2*n+5):K)*(2*n+5:K)*((u ᵥ* B^k) ⬝ᵥ Φ (squareBush n) B) := by ring
    _ = 0 := by
      have e1 : (extensionFactor k (2*n+5):K)*(2*n+5:K)*(n+2:K)^2*((u ᵥ* B^k) ⬝ᵥ Φ (pairTree n) B)=1 := by
        convert h1 using 1; ring
      have e2 : (extensionFactor k (2*n+5):K)*(2*n+5:K)*(n+2:K)*((u ᵥ* B^k) ⬝ᵥ Φ (mixTree n) B)=1 := by
        convert h2 using 1; ring
      have e3 : (extensionFactor k (2*n+5):K)*(2*n+5:K)*((u ᵥ* B^k) ⬝ᵥ Φ (squareBush n) B)=1 := by
        exact h3
      rw [e1,e2,e3]
      ring

/-- Nonnegative absolute donors have exact moments on each reachable
row throughout the shallow paid part. The degree-zero condition is
the row sum itself. -/
theorem shallow_live_moment {A : Matrix I I K} {b : I → K} {p q k n : ℕ} {i : I}
    (ho : HasOrder p A b)
    (gap : ∀ j≤q,b ⬝ᵥ (A^j *ᵥ 1)=(fun i=>|b i|) ⬝ᵥ ((absMatrix A)^j *ᵥ 1))
    (hp : k+2*n+5 ≤ p) (hq : k+2 ≤ q)
    (live : 0 < ((fun i=>|b i|) ᵥ* (absMatrix A)^k) i) :
    (n+2:K)*(absMatrix A *ᵥ (absMatrix A *ᵥ 1)^(n+1)) i =
      ((absMatrix A *ᵥ 1) i)^(n+2) := by
  let B := absMatrix A
  let u : I → K := fun i => |b i|
  let w := u ᵥ* B^k
  have hwAll : ∀ m : ℕ, ∀ j, 0 ≤ (u ᵥ* B^m) j := by
    intro m
    induction m with
    | zero => simpa only [pow_zero,Matrix.vecMul_one] using fun j => abs_nonneg (b j)
    | succ k ih =>
      intro j
      rw [pow_succ,←Matrix.vecMul_vecMul,Matrix.vecMul_apply_eq_sum]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (abs_nonneg (A l j))
  have hw : ∀ j,0 ≤ w j := hwAll k
  have h := prefixed_square_zero (B := B) (u := u) (k := k) (n := n)
    (fun t ht hh => abs_shallow_order ho gap t ht hh) hp hq
  change ∑ j,w j*((n+2:K)*(B *ᵥ (B *ᵥ 1)^(n+1)) j-((B *ᵥ 1) j)^(n+2))^2=0 at h
  have hi := Finset.single_le_sum (f := fun j=>w j*((n+2:K)*(B *ᵥ (B *ᵥ 1)^(n+1)) j-((B *ᵥ 1) j)^(n+2))^2)
    (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ i)
  rw [h] at hi
  have z := le_antisymm hi (mul_nonneg (hw i) (sq_nonneg _))
  have zz := (mul_eq_zero.mp z).resolve_left live.ne'
  rw [pow_two] at zz
  exact sub_eq_zero.mp ((mul_eq_zero.mp zz).elim id id)


end RKResearch.Certified.ShallowTallPacking
