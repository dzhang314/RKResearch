module
public import RKResearch.OrderConditions
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.FixedStageLeastSquares
open scoped BigOperators

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- A scaled absolute-value subgradient is a global supporting functional.
No division by the penalty parameter is needed, including at zero. -/
theorem abs_support (x y d l : K) (_hl : 0 ≤ l)
    (hd : -l ≤ d ∧ d ≤ l) (hx : d*x=l*|x|) :
    d*(y-x) ≤ l*(|y|-|x|) := by
  have ha : |d| ≤ l := abs_le.mpr hd
  have hy : d*y ≤ l*|y| := by
    calc
      d*y ≤ |d*y| := le_abs_self _
      _ = |d| * |y| := abs_mul _ _
      _ ≤ l*|y| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  nlinarith only [hy,hx]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
/-- Exact expansion of the least-squares difference in the direction
of a change of weights. This part needs no order on the coefficient ring. -/
theorem energy_difference
    (L : (ι → K) →ₗ[K] (τ → K)) (r : τ → K) (x y : ι → K) :
    (∑ t, (L y t-r t)^2) - (∑ t, (L x t-r t)^2) =
      2*(∑ t, (L x t-r t)*L (y-x) t) + ∑ t, (L (y-x) t)^2 := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_sub]
  simp only [Pi.sub_apply]
  ring

/-- A normal-equation or scaled-subgradient certificate implies the
global bound, including the exact nonnegative quadratic remainder. -/
theorem penalized_gap
    (L : (ι → K) →ₗ[K] (τ → K)) (r : τ → K)
    (x y d : ι → K) (l : K) (hl : 0 ≤ l)
    (hd : ∀ i, -l ≤ d i ∧ d i ≤ l)
    (hx : ∀ i, d i*x i=l*|x i|)
    (hstat : (∑ t, (L x t-r t)*L (y-x) t) +
      (∑ i, d i*(y i-x i)) = 0) :
    (∑ t, (L x t-r t)^2) + 2*l*(∑ i, |x i|) +
      (∑ t, (L (y-x) t)^2) ≤
      (∑ t, (L y t-r t)^2) + 2*l*(∑ i, |y i|) := by
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    abs_support (x i) (y i) (d i) l hl (hd i) (hx i))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  have he := energy_difference L r x y
  linarith only [hs,he,hstat]

omit [Fintype ι] in
/-- The usual least-squares certificate is the zero-penalty case. -/
theorem ordinary_gap
    (L : (ι → K) →ₗ[K] (τ → K)) (r : τ → K) (x y : ι → K)
    (hstat : ∑ t, (L x t-r t)*L (y-x) t=0) :
    (∑ t, (L x t-r t)^2) + (∑ t, (L (y-x) t)^2) ≤
      ∑ t, (L y t-r t)^2 := by
  have he := energy_difference L r x y
  linarith only [he,hstat]

/-- If a penalized optimum is compared only with vectors with no larger
cancellation norm, it also minimizes the unpenalized squared error. -/
theorem budget_optimal
    (L : (ι → K) →ₗ[K] (τ → K)) (r : τ → K)
    (x y d : ι → K) (l : K) (hl : 0 ≤ l)
    (hd : ∀ i, -l ≤ d i ∧ d i ≤ l)
    (hx : ∀ i, d i*x i=l*|x i|)
    (hstat : (∑ t, (L x t-r t)*L (y-x) t) +
      (∑ i, d i*(y i-x i)) = 0)
    (hbudget : ∑ i, |y i| ≤ ∑ i, |x i|) :
    (∑ t, (L x t-r t)^2) ≤ ∑ t, (L y t-r t)^2 := by
  have hgap := penalized_gap L r x y d l hl hd hx hstat
  have hn : 0 ≤ ∑ t, (L (y-x) t)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := mul_le_mul_of_nonneg_left hbudget (mul_nonneg (by norm_num : (0:K) ≤ 2) hl)
  linarith only [hgap,hn,hb]

/-- A coordinate-level linear penalty certificate is exact on a whole
closed interval once its affine endpoint inequalities are checked. -/
theorem affine_nonneg_interval (a b lo hi t : K) (ht : lo ≤ t ∧ t ≤ hi)
    (hlo : 0 ≤ a+lo*b) (hhi : 0 ≤ a+hi*b) : 0 ≤ a+t*b := by
  by_cases hb : 0 ≤ b
  · have h := mul_le_mul_of_nonneg_right ht.1 hb
    linarith only [h,hlo]
  · have h := mul_le_mul_of_nonpos_right ht.2 (le_of_not_ge hb)
    linarith only [h,hhi]

/-- The analogous endpoint and slope certificate for the terminal ray. -/
theorem affine_nonneg_ray (a b lo t : K) (ht : lo ≤ t)
    (hlo : 0 ≤ a+lo*b) (hb : 0 ≤ b) : 0 ≤ a+t*b := by
  have h := mul_le_mul_of_nonneg_right ht hb
  linarith only [h,hlo]

/-- The residual map determines uniqueness on a feasible direction
whenever a positive quadratic remainder can vanish only at zero. -/
theorem penalized_unique
    (L : (ι → K) →ₗ[K] (τ → K)) (r : τ → K)
    (x y d : ι → K) (l : K) (hl : 0 ≤ l)
    (hd : ∀ i, -l ≤ d i ∧ d i ≤ l)
    (hx : ∀ i, d i*x i=l*|x i|)
    (hstat : (∑ t, (L x t-r t)*L (y-x) t) +
      (∑ i, d i*(y i-x i)) = 0)
    (heq : (∑ t, (L x t-r t)^2)+2*l*(∑ i, |x i|) =
      (∑ t, (L y t-r t)^2)+2*l*(∑ i, |y i|))
    (hinj : L (y-x)=0 → y=x) : y=x := by
  have hgap := penalized_gap L r x y d l hl hd hx hstat
  have hn : 0 ≤ ∑ t, (L (y-x) t)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : ∑ t, (L (y-x) t)^2=0 := by linarith only [hgap,hn,heq]
  have hv := (Finset.sum_eq_zero_iff_of_nonneg
    (fun t _ => sq_nonneg (L (y-x) t))).mp hz
  apply hinj
  funext t
  exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (hv t (Finset.mem_univ _))

section Rows
variable {κ : Type*} [Fintype κ]
open RKResearch
open scoped Matrix

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype τ] in
/-- The finite family of weighted elementary weights is a linear map
of the output vector at fixed stage matrix. The weights can encode any
normalization, including multiplication by the tree factorial. -/
def treeWeightMap (A : Matrix ι ι K) (ts : τ → FiniteRootedTree)
    (w : τ → K) : (ι → K) →ₗ[K] (τ → K) where
  toFun b t := w t*(b ⬝ᵥ Φ (ts t) A)
  map_add' b c := by
    funext t
    simp only [Pi.add_apply,dotProduct,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' k b := by
    funext t
    change w t*(∑ i, (k*b i)*Φ (ts t) A i) =
      k*(w t*(∑ i, b i*Φ (ts t) A i))
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype τ] in
@[simp] theorem treeWeightMap_apply (A : Matrix ι ι K)
    (ts : τ → FiniteRootedTree) (w : τ → K) (b : ι → K) (t : τ) :
    treeWeightMap A ts w b t=w t*(b ⬝ᵥ Φ (ts t) A) := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype τ] in
/-- Any two order-p output vectors have equal lower-order normalized
elementary weights. Their difference is in the lower-order kernel. -/
theorem order_direction (A : Matrix ι ι K) (ts : τ → FiniteRootedTree)
    (p : ℕ) (hgrade : ∀ t, (ts t).order ≤ p)
    (x y : ι → K) (hx : HasOrder p A x) (hy : HasOrder p A y) :
    treeWeightMap A ts (fun t => ((ts t).factorial : K)) (y-x)=0 := by
  rw [map_sub]
  funext t
  simp only [Pi.sub_apply,Pi.zero_apply,treeWeightMap_apply]
  rw [hx _ (hgrade t),hy _ (hgrade t),sub_self]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A weighted combination of lower-order rows provides the normal
equation certificate, without having to exhibit a nullspace basis. -/
theorem row_stationarity (U : τ → ι → K) (V : κ → ι → K)
    (e : τ → K) (d z : ι → K) (m : κ → K)
    (hrow : ∀ i, (∑ t, e t*U t i)+d i=∑ j, m j*V j i)
    (hz : ∀ j, ∑ i, V j i*z i=0) :
    (∑ t, e t*(∑ i, U t i*z i)) + (∑ i, d i*z i)=0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ),← Finset.sum_add_distrib]
  calc
    ∑ i, ((∑ t, e t*(U t i*z i))+d i*z i)
        = ∑ i, ((∑ t, e t*U t i)+d i)*z i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [add_mul,Finset.sum_mul]
          simp only [mul_assoc]
    _ = ∑ i, (∑ j, m j*V j i)*z i := by simp only [hrow]
    _ = ∑ j, m j*(∑ i, V j i*z i) := by
          simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
          rw [Finset.sum_comm]
    _ = 0 := by simp [hz]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype τ] in
theorem treeWeightMap_rows (A : Matrix ι ι K) (ts : τ → FiniteRootedTree)
    (w : τ → K) (b : ι → K) (t : τ) :
    treeWeightMap A ts w b t=∑ i, (w t*Φ (ts t) A i)*b i := by
  rw [treeWeightMap_apply,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- An RK certificate consisting of lower-order row multipliers and
scaled output-weight subgradients gives a global lower error bound for
every other order-p output on the fixed stage matrix. The principal
tree family may use any chosen weights and exact target coefficients. -/
theorem rk_budget_optimal (A : Matrix ι ι K) (ts : τ → FiniteRootedTree)
    (us : κ → FiniteRootedTree) (w r : τ → K) (p : ℕ)
    (hgrade : ∀ j, (us j).order ≤ p) (x y d : ι → K) (m : κ → K) (l : K)
    (hx : HasOrder p A x) (hy : HasOrder p A y) (hl : 0 ≤ l)
    (hd : ∀ i, -l ≤ d i ∧ d i ≤ l)
    (hs : ∀ i, d i*x i=l*|x i|)
    (hrow : ∀ i,
      (∑ t, (treeWeightMap A ts w x t-r t)*(w t*Φ (ts t) A i))+d i =
        ∑ j, m j*(((us j).factorial : K)*Φ (us j) A i))
    (hbudget : ∑ i, |y i| ≤ ∑ i, |x i|) :
    (∑ t, (treeWeightMap A ts w x t-r t)^2) ≤
      ∑ t, (treeWeightMap A ts w y t-r t)^2 := by
  apply budget_optimal (treeWeightMap A ts w) r x y d l hl hd hs _ hbudget
  have hz := order_direction A us p hgrade x y hx hy
  have hz' : ∀ j, ∑ i, (((us j).factorial : K)*Φ (us j) A i)*(y i-x i)=0 := by
    intro j
    have h := congrFun hz j
    rw [treeWeightMap_rows] at h
    exact h
  have hstat := row_stationarity (fun t i => w t*Φ (ts t) A i)
    (fun j i => ((us j).factorial : K)*Φ (us j) A i)
    (fun t => treeWeightMap A ts w x t-r t) d (y-x) m hrow hz'
  simpa only [treeWeightMap_rows (b:=y-x),Pi.sub_apply] using hstat

/-- Transfer a finite rational certificate to every ordered field. -/
theorem rat_rk_budget_optimal
    (A : Matrix ι ι ℚ) (ts : τ → FiniteRootedTree)
    (us : κ → FiniteRootedTree) (w r : τ → ℚ) (p : ℕ)
    (hgrade : ∀ j, (us j).order ≤ p) (x d : ι → ℚ) (m : κ → ℚ) (l : ℚ)
    (hx : HasOrder p A x) (hl : 0 ≤ l)
    (hd : ∀ i, -l ≤ d i ∧ d i ≤ l)
    (hs : ∀ i, d i*x i=l*|x i|)
    (hrow : ∀ i,
      (∑ t, (treeWeightMap A ts w x t-r t)*(w t*Φ (ts t) A i))+d i =
        ∑ j, m j*(((us j).factorial : ℚ)*Φ (us j) A i))
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (y : ι → F) (hy : HasOrder p (A.map (Rat.castHom F)) y)
    (hbudget : ∑ i, |y i| ≤ ∑ i, |(x i : F)|) :
    (∑ t, (treeWeightMap (A.map (Rat.castHom F)) ts
      (fun t => (w t : F)) (fun i => (x i : F)) t-(r t : F))^2) ≤
    ∑ t, (treeWeightMap (A.map (Rat.castHom F)) ts
      (fun t => (w t : F)) y t-(r t : F))^2 := by
  let f := Rat.castHom F
  apply rk_budget_optimal (A.map f) ts us (f ∘ w) (f ∘ r) p hgrade
    (f ∘ x) y (f ∘ d) (f ∘ m) (f l) (hx.map f) hy
  · change 0 ≤ (l : F)
    exact_mod_cast hl
  · intro i
    change -(l : F) ≤ (d i : F) ∧ (d i : F) ≤ (l : F)
    exact_mod_cast hd i
  · intro i
    change (d i : F)*(x i : F)=(l : F)*|(x i : F)|
    exact_mod_cast hs i
  · intro i
    have h := congrArg f (hrow i)
    simp only [map_add,map_sum,map_sub,map_mul,map_natCast,treeWeightMap_apply,
      RingHom.map_dotProduct,map_Φ] at h
    simpa only [Function.comp_apply, treeWeightMap_apply, ← map_Φ f] using h
  · exact hbudget

end Rows

end RKResearch.Certified.FixedStageLeastSquares
