module

public import RKCert.ReviewedNative.GradedColumns

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKSix
open RKResearch FiniteRootedTree
open scoped FiniteRootedTree Matrix
/-! An operator expression is merely a convenient certificate format for finitely many
ordinary tree moments. Its interpretation is always the actual tableau and literal clock. -/
inductive Op (K : Type*) where
  | ident | prim | clock
  | sub (a b : Op K)
  | mul (a b : Op K)
  | scale (k : K) (a : Op K)

namespace Op
variable {K : Type*} [Field K] {s : ℕ}
def eval (A : Matrix (Fin s) (Fin s) K) : Op K → (Fin s → K) →ₗ[K] (Fin s → K)
  | .ident => LinearMap.id
  | .prim => mat A
  | .clock => diag (nodes A)
  | .sub a b => eval A a - eval A b
  | .mul a b => (eval A a).comp (eval A b)
  | .scale k a => k • eval A a

def foldTree : Op K → (FiniteRootedTree→K) → FiniteRootedTree→K
  | .ident, f => f
  | .prim, f => fun t => f (.leaf ◂ t)
  | .clock, f => fun t => f (t ◂ .leaf)
  | .sub a b, f => fun t=>foldTree a f t - foldTree b f t
  | .mul a b, f => foldTree b (foldTree a f)
  | .scale k a, f => fun t=> k * foldTree a f t

theorem foldTree_eq (A : Matrix (Fin s) (Fin s) K) (g : Op K)
    (l : (Fin s → K)→ₗ[K] K) (t : FiniteRootedTree) :
    l (eval A g (Φ t A)) = foldTree g (fun t=>l (Φ t A)) t := by
  induction g generalizing l t with
  | ident => rfl
  | prim =>
    congr 1;ext i;simp [eval]
  | clock =>
    congr 1;ext i;simp [eval,mul_comm]
  | sub a b ha hb =>
    change l (eval A a _-eval A b _) = _
    rw [map_sub,ha,hb];rfl
  | scale k a h =>
    change l (k • eval A a _) = _
    rw [map_smul,h];rfl
  | mul a b ha hb =>
    change (l.comp (eval A a)) (eval A b (Φ t A))=_
    rw [hb]
    have h : (fun t => (l.comp (eval A a)) (Φ t A))=foldTree a (fun t=>l (Φ t A)) :=
      funext (ha l)
    rw [h];rfl

def height : Op K→ℕ
  | .ident=>0 | .prim=>1 | .clock=>1
  | .sub a b=>max (height a) (height b)
  | .mul a b=>height a+height b
  | .scale _ a=>height a

theorem foldTree_congr (g : Op K) (t : FiniteRootedTree) (f f' : FiniteRootedTree→K)
    (h : ∀ u, (u.order:ℕ) ≤ (t.order:ℕ)+height g → f u=f' u) :
    foldTree g f t=foldTree g f' t := by
  induction g generalizing t f f' with
  | ident => exact h t (by simp [height])
  | prim => exact h _ (by simp [height,order, PNat.add_coe,Nat.add_comm])
  | clock => exact h _ (by simp [height,order, PNat.add_coe])
  | sub a b ha hb =>
    change foldTree a f t-foldTree b f t=_
    rw [ha t f f' (fun u hu=>h u (by dsimp [height];omega)),
      hb t f f' (fun u hu=>h u (by dsimp [height];omega))];rfl
  | scale k a ha =>
    change k*foldTree a f t=_;rw [ha t f f' h];rfl
  | mul a b ha hb =>
    apply hb
    intro u hu
    apply ha
    intro v hv
    exact h _ (by dsimp [height];omega)

def expectation (g : Op K) : K := foldTree g (fun t => (((t.factorial:ℕ):K))⁻¹) .leaf

theorem expectation_eq {A : Matrix (Fin s) (Fin s) K} {b : (Fin s → K)} {p : ℕ}
    (ho : HasOrder p A b) (g : Op K) (hg : height g+1≤p) :
    row b (eval A g 1) = expectation g := by
  change row b (eval A g (Φ .leaf A))=_
  rw [foldTree_eq]
  apply foldTree_congr
  intro t ht
  have ht' : (t.order:ℕ)≤p := by change (t.order:ℕ)≤1+height g at ht; omega
  exact eq_inv_of_mul_eq_one_left (by simpa only [row_apply,mul_comm] using ho t ht')

end Op
end RKResearch.Certified.Graded.SDIRKSix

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
