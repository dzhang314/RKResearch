module

public import RKCert.ReviewedNative.SDIRKSixWords

@[expose] public section

/-! Scalar adjoint action of a literal tableau/clock word. A seed indexed by tree order
carries the common inverse forest factorial. No positivity or characteristic assumption. -/
namespace RKResearch.Certified.Graded.ScalarWordMoments
open RKResearch FiniteRootedTree SDIRKSix
open scoped FiniteRootedTree Matrix
variable {K : Type*} [Field K]

/-- `m n` reads a monomial of degree `n-1`. A unary root integrates; a clock
raises the degree without its reciprocal. Composition runs through the adjoint. -/
def scalar : Op K → (ℕ → K) → ℕ → K
  | .ident, m => m
  | .prim, m => fun n => m (n + 1) / (n : K)
  | .clock, m => fun n => m (n + 1)
  | .sub a b, m => fun n => scalar a m n - scalar b m n
  | .mul a b, m => scalar b (scalar a m)
  | .scale k a, m => fun n => k * scalar a m n

def treeRow (m : ℕ → K) (t : FiniteRootedTree) : K :=
  m (t.order : ℕ) / ((t.forestFactorial : ℕ) : K)

/-- The scalar action is not an assumed polynomial model: it commutes with
literal rooted-tree extension for every input tree and every scalar row. -/
theorem foldTree_treeRow (w : Op K) (m : ℕ → K) :
    Op.foldTree w (treeRow m) = treeRow (scalar w m) := by
  induction w generalizing m with
  | ident => rfl
  | prim =>
    funext t
    simp only [Op.foldTree, treeRow, scalar, order, forestFactorial,
      PNat.mul_coe, PNat.add_coe, PNat.one_coe, Nat.cast_mul,
      one_mul, Nat.add_comm 1, div_div]
  | clock =>
    funext t
    simp only [Op.foldTree, treeRow, scalar, order, forestFactorial,
      PNat.add_coe, PNat.one_coe, mul_one]
  | sub a b ha hb =>
    funext t
    change Op.foldTree a (treeRow m) t - Op.foldTree b (treeRow m) t = _
    rw [ha, hb]
    exact (sub_div _ _ _).symm
  | mul a b ha hb =>
    change Op.foldTree b (Op.foldTree a (treeRow m)) = _
    rw [ha, hb]
    rfl
  | scale k a ha =>
    funext t
    change k * Op.foldTree a (treeRow m) t = _
    rw [ha]
    exact (mul_div_assoc _ _ _).symm

/-- The usual output integral reads `X^(n-1)` as `1/n`. -/
def terminal (n : ℕ) : K := (n : K)⁻¹

theorem expectation_eq_scalar (w : Op K) : Op.expectation w = scalar w terminal 1 := by
  have seed : (fun t : FiniteRootedTree => (((t.factorial : ℕ) : K))⁻¹) = treeRow terminal := by
    funext t
    simp [treeRow, terminal, factorial, PNat.mul_coe, div_eq_mul_inv, mul_comm]
  rw [Op.expectation, seed, foldTree_treeRow]
  simp [treeRow]

/-- An ordinary `HasOrder` proof pays exactly `height w + 1` for this
literal linear combination of decorated physical words. -/
theorem row_eval_eq_scalar {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasOrder p A b) (w : Op K) (paid : Op.height w + 1 ≤ p) :
    row b (Op.eval A w 1) = scalar w terminal 1 :=
  (Op.expectation_eq ho w paid).trans (expectation_eq_scalar w)

end RKResearch.Certified.Graded.ScalarWordMoments
