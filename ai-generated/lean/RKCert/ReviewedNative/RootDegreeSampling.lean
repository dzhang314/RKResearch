module
public import RKCert.ReviewedNative.AlgebraSampling

@[expose] public section
namespace RKResearch.Certified.RootDegreeSampling
open RKResearch FiniteRootedTree FilteredShift AlgebraSampling
open scoped FiniteRootedTree
noncomputable section

variable {K B P : Type*} [CommSemiring K] [CommSemiring B] [Algebra K B]
    [CommSemiring P] [Algebra K P]

/-- Number of branches incident to the root. The ordered Butcher-product
syntax adds one branch, without affecting the other root branches. -/
def rootDegree : FiniteRootedTree → ℕ
  | .leaf => 0
  | .butcherProduct t _ => rootDegree t+1

theorem rootDegree_lt_order (t : FiniteRootedTree) : rootDegree t<t.order.val := by
  induction t with
  | leaf => decide
  | butcherProduct t u ih _ =>
    have hu:=u.order.pos
    simp only [rootDegree,order,PNat.add_coe]
    omega

/-- Form the polynomial in the current row's sampling coordinates
using arbitrary reconstructed values for child trees. -/
def rootPolynomial (L : B→ₗ[K] P) (f : FiniteRootedTree→B) : FiniteRootedTree→P
  | .leaf => 1
  | .butcherProduct t u => rootPolynomial L f t * L (f u)

theorem rootPolynomial_filtered
    (L : B→ₗ[K] P) (f : FiniteRootedTree→B)
    (V : ℕ→Submodule K P) (hone : (1:P)∈V 0)
    (hmul : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (hL : ∀ v,L v∈V 1) (t : FiniteRootedTree) :
    rootPolynomial L f t∈V (rootDegree t) := by
  induction t with
  | leaf => exact hone
  | butcherProduct t u ih _ =>
    exact hmul _ _ _ _ ih (hL _)

/-- A tree of large root degree has only short branches. Consequently
the entire root polynomial is exact even when a reconstruction is
known only on trees of bounded order. -/
theorem rootPolynomial_eq_of_order
    (L : B→ₗ[K] P) (f g : FiniteRootedTree→B) (n : ℕ)
    (hfg : ∀ t,t.order.val≤n → f t=g t)
    (t : FiniteRootedTree) (ht : t.order.val≤n+rootDegree t) :
    rootPolynomial L f t=rootPolynomial L g t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ih _ =>
    have hrt:=rootDegree_lt_order t
    have hu:=u.order.pos
    simp only [rootDegree,order,PNat.add_coe] at ht
    rw [rootPolynomial,rootPolynomial,ih (by omega),hfg u (by omega)]

/-- The difference between two sampling maps that agree on degree at
most d is insensitive to branch reconstruction errors on every tree
of order at most n+d+1. This is the reuse lemma in dyadic sampling. -/
theorem band_reconstruction
    (L : B→ₗ[K] P) (f g : FiniteRootedTree→B)
    (T : P→ₗ[K] B) (V : ℕ→Submodule K P) (mono : Monotone V)
    (hone : (1:P)∈V 0)
    (hmul : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (hL : ∀ v,L v∈V 1) (n d : ℕ)
    (hfg : ∀ t,t.order.val≤n→f t=g t)
    (hT : ∀ v∈V d,T v=0)
    (t : FiniteRootedTree) (ht : t.order.val≤n+d+1) :
    T (rootPolynomial L f t)=T (rootPolynomial L g t) := by
  by_cases hr : rootDegree t≤d
  · rw [hT _ (mono hr (rootPolynomial_filtered L f V hone hmul hL t)),
        hT _ (mono hr (rootPolynomial_filtered L g V hone hmul hL t))]
  · rw [rootPolynomial_eq_of_order L f g n hfg t (by omega)]

/-- The undifferenced base sampler needs only the previous prefix. -/
theorem base_reconstruction
    (L : B→ₗ[K] P) (f g : FiniteRootedTree→B)
    (n : ℕ) (hfg : ∀ t,t.order.val≤n→f t=g t)
    (t : FiniteRootedTree) (ht : t.order.val≤n+1) :
    rootPolynomial L f t=rootPolynomial L g t := by
  cases t with
  | leaf => rfl
  | butcherProduct t u =>
    apply rootPolynomial_eq_of_order L f g n hfg
    simp only [rootDegree]
    omega

open scoped BigOperators in
/-- Assembly of a base sampler with any finite collection of valid
degree bands. The schedule enters solely through the branch-order
and band-annihilation hypotheses. -/
theorem assemble_bands {ι : Type*} [Fintype ι]
    (L : B→ₗ[K] P) (base : P→ₗ[K] B)
    (T : ι→(P→ₗ[K] B)) (f₀ g : FiniteRootedTree→B)
    (f : ι→FiniteRootedTree→B) (V : ℕ→Submodule K P)
    (mono : Monotone V) (hone : (1:P)∈V 0)
    (hmul : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (hL : ∀ v,L v∈V 1)
    (n₀ : ℕ) (n d : ι→ℕ)
    (h₀ : ∀ t,t.order.val≤n₀→f₀ t=g t)
    (hf : ∀ i t,t.order.val≤n i→f i t=g t)
    (hz : ∀ i v,v∈V (d i)→T i v=0)
    (t : FiniteRootedTree) (ht₀ : t.order.val≤n₀+1)
    (ht : ∀ i,t.order.val≤n i+d i+1) :
    base (rootPolynomial L f₀ t)+∑ i,T i (rootPolynomial L (f i) t) =
    base (rootPolynomial L g t)+∑ i,T i (rootPolynomial L g t) := by
  rw [base_reconstruction L f₀ g n₀ h₀ t ht₀]
  congr 1
  exact Finset.sum_congr rfl fun i _=>
    band_reconstruction L (f i) g (T i) V mono hone hmul hL
      (n i) (d i) (hf i) (hz i) t (ht i)

/-- The root polynomial of a true reference algebra gives the same
sampled polynomial as in the existing algebra sampling theorem. -/
theorem rootPolynomial_algebraWeight
    (e : P→ₐ[K] B) (L : B→ₗ[K] P) (D : B→ₗ[K] B)
    (h : ∀ v,e (L v)=D v) (t : FiniteRootedTree) :
    rootPolynomial L (algebraWeight D) t=sampledAlgebraWeight e L t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ih _ =>
    change rootPolynomial L (algebraWeight D) t * L (algebraWeight D u) =
      sampledAlgebraWeight e L t * L (e (sampledAlgebraWeight e L u))
    rw [ih,eval_sampledAlgebraWeight e L D h u]

/-- A batch built at the last positive multiple of its period has the
needed branch reconstruction order throughout the next period. -/
theorem batch_period (p m : ℕ) (hm : 0<m) (hp : m<p) :
    let n := m*((p-1)/m)
    m≤n ∧ n<p ∧ p≤n+m ∧ m∣n := by
  dsimp
  have he := Nat.mod_add_div (p-1) m
  have hr := Nat.mod_lt (p-1) hm
  have hq : 0<(p-1)/m := Nat.div_pos (by omega) hm
  have hmul : m≤m*((p-1)/m) := by
    calc
      m = m*1 := by simp
      _ ≤ m*((p-1)/m) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hmul,by omega,by omega,⟨_,rfl⟩⟩

open scoped Matrix in
/-- The actual weight vector of a chronological sampling batch agrees
with its root polynomial whenever its rows implement the corresponding
linear sample maps on earlier weights. -/
theorem batch_weight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι K) (idx : κ→ι) (L : B→ₗ[K] P)
    (S : P→ₐ[K] (κ→K)) (f : FiniteRootedTree→B)
    (h : ∀ u i,(A *ᵥ Φ u A) (idx i)=S (L (f u)) i)
    (t : FiniteRootedTree) :
    (fun i=>Φ t A (idx i))=S (rootPolynomial L f t) := by
  induction t with
  | leaf => funext i; simp [Φ,rootPolynomial]
  | butcherProduct t u ih _ =>
    funext i
    change Φ t A (idx i)*(A *ᵥ Φ u A) (idx i)=
      S (rootPolynomial L f t * L (f u)) i
    rw [map_mul,h u i,←ih]
    rfl

end
end RKResearch.Certified.RootDegreeSampling
