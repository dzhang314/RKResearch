module

public import RKCert.ReviewedNative.GradedPrimitives
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

namespace RKResearch.Certified.Graded.TreeCoordinate

open RKResearch FiniteRootedTree Polynomial
open scoped FiniteRootedTree Matrix Polynomial
noncomputable section

/-- A polynomial vector field indexed by rooted trees at the origin.
Each component is the product of the coordinates of its root branches. -/
def field {S : Type*} [CommSemiring S] (y : FiniteRootedTree → S) :
    FiniteRootedTree → S
  | leaf => 1
  | t ◂ u => field y t * y u

/-- Finite, deliberately noncanonical enumeration of ordered tree
representatives of bounded grade. Canonical enumeration is not required
for this universal polynomial-field test. -/
def treesUpTo : ℕ → List FiniteRootedTree
  | 0 => []
  | n+1 => leaf :: (treesUpTo n).flatMap
      (fun t => (treesUpTo n).map (fun u => t ◂ u))

theorem mem_treesUpTo (t : FiniteRootedTree) (p : ℕ) (ht : t.order ≤ p) :
    t ∈ treesUpTo p := by
  induction p generalizing t with
  | zero => have := t.order.pos; omega
  | succ p ih =>
    cases t with
    | leaf => simp [treesUpTo]
    | butcherProduct t u =>
      have hh : (t.order : ℕ)+(u.order : ℕ) ≤ p+1 := by simpa only [order,PNat.add_coe] using ht
      have ht' : (t.order : ℕ) ≤ p := by have := u.order.pos; omega
      have hu' : (u.order : ℕ) ≤ p := by have := t.order.pos; omega
      exact List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨t, ih t ht', List.mem_map.mpr ⟨u, ih u hu', rfl⟩⟩)

/-- Only the finitely many grades through p are needed for order p. -/
@[instance_reducible] noncomputable def finiteGrades (p : ℕ) : Fintype {t : FiniteRootedTree // t.order ≤ p} := by
  classical
  exact Fintype.ofFinset (p := {t : FiniteRootedTree | t.order ≤ p}) ((treesUpTo p).toFinset.filter (fun t => t.order≤p))
    (by intro t; simp only [Finset.mem_filter,List.mem_toFinset]; exact
         ⟨fun h => h.2, fun h => ⟨mem_treesUpTo t p h,h⟩⟩)


/-- A component depends only on coordinates of strictly smaller grade,
which makes this field triangular in the order of the trees. -/
theorem field_congr_below {S : Type*} [CommSemiring S]
    (t : FiniteRootedTree) (y z : FiniteRootedTree → S)
    (h : ∀ u : FiniteRootedTree, (u.order : ℕ) < t.order → y u=z u) :
    field y t = field z t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    have ht' : (t.order : ℕ) < (t ◂ u).order := by
      simp only [order,PNat.add_coe]; have := u.order.pos; omega
    have hu' : (u.order : ℕ) < (t ◂ u).order := by
      simp only [order,PNat.add_coe]; have := t.order.pos; omega
    rw [field,field,ht (fun v hv => h v (hv.trans ht')),h u hu']

/-- The restricted polynomial field is independent of how the missing
higher-grade coordinates are extended. -/
def restrictedField {S : Type*} [CommSemiring S] (p : ℕ)
    (y : {t : FiniteRootedTree // t.order ≤ p} → S)
    (t : {t : FiniteRootedTree // t.order ≤ p}) : S :=
  field (fun u => if h : (u.order : ℕ)≤p then y ⟨u,h⟩ else 0) t.val

theorem restrictedField_extend {S : Type*} [CommSemiring S] (p : ℕ)
    (y : FiniteRootedTree → S) (t : {t : FiniteRootedTree // t.order ≤ p}) :
    restrictedField p (fun u => y u.val) t = field y t.val := by
  apply field_congr_below
  intro u hu
  simp only [dif_pos (hu.le.trans t.property)]

section Linearization
variable {S : Type*} [CommRing S]

/-- Directional derivative of the universal tree-coordinate field,
computed directly by the product rule. -/
def differential (y z : FiniteRootedTree → S) : FiniteRootedTree → S
  | leaf => 0
  | t ◂ u => differential y z t * y u + field y t * z u

theorem differential_add (y z w : FiniteRootedTree → S) (t : FiniteRootedTree) :
    differential y (z+w) t = differential y z t+differential y w t := by
  induction t with
  | leaf => simp [differential]
  | butcherProduct t u ht hu =>
    simp only [differential,ht,Pi.add_apply]
    ring

theorem differential_smul (y z : FiniteRootedTree → S) (a : S) (t : FiniteRootedTree) :
    differential y (a•z) t = a*differential y z t := by
  induction t with
  | leaf => simp [differential]
  | butcherProduct t u ht hu =>
    simp only [differential,ht,Pi.smul_apply,smul_eq_mul]
    ring

/-- The derivative has no term independent of the perturbation. -/
theorem differential_mem_ideal (I : Ideal S) (y z : FiniteRootedTree → S)
    (hz : ∀ t, z t ∈ I) (t : FiniteRootedTree) : differential y z t ∈ I := by
  induction t with
  | leaf => exact I.zero_mem
  | butcherProduct t u ht hu =>
    exact I.add_mem (I.mul_mem_right _ ht) (I.mul_mem_left _ (hz u))

/-- Exact algebraic Taylor remainder. For h-adic applications take the
ideal of perturbations divisible by h^k. No smoothness hypothesis or
analytic Taylor theorem is involved. -/
theorem field_taylor (I : Ideal S) (y z : FiniteRootedTree → S)
    (hz : ∀ t, z t ∈ I) (t : FiniteRootedTree) :
    field (y+z) t-field y t-differential y z t ∈ I*I := by
  induction t with
  | leaf => simp [field,differential]
  | butcherProduct t u ht hu =>
    simp only [field,differential,Pi.add_apply]
    have he :
        field (y+z) t * (y u+z u) - field y t*y u -
          (differential y z t*y u+field y t*z u) =
        (field (y+z) t-field y t-differential y z t)*(y u+z u) +
          differential y z t*z u := by ring
    rw [he]
    exact (I*I).add_mem ((I*I).mul_mem_right _ ht)
      (Ideal.mul_mem_mul (differential_mem_ideal I y z hz t) (hz u))

end Linearization

section Tableau
variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Evaluating the tree field on the tableau's stage values gives the
ordinary Butcher weight vectors. No explicitness assumption is needed. -/
theorem field_stage (A : Matrix ι ι R) (t : FiniteRootedTree) (i : ι) :
    field (fun u => (A.mulVec (Φ u A)) i) t = Φ t A i := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    change field (fun v => (A.mulVec (Φ v A)) i) t * (A.mulVec (Φ u A)) i =
      Φ t A i * (A.mulVec (Φ u A)) i
    rw [ht]

/-- Any solution of the coupled tree-coordinate stage equations has the
canonical stages, even for an implicit tableau. -/
theorem stage_unique (A : Matrix ι ι R) (Y : FiniteRootedTree → ι → R)
    (h : ∀ t i, Y t i = (A.mulVec (fun j => field (fun u => Y u j) t)) i) :
    ∀ t, (fun i => field (fun u => Y u i) t) = Φ t A := by
  intro t
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    funext i
    change field (fun v => Y v i) t * Y u i = Φ t A i * (A.mulVec (Φ u A)) i
    rw [congrFun ht i,h u i,hu]

end Tableau

section Exact
variable {K : Type*} [Field K] [CharZero K]

/-- Exact solution at zero: the coordinate of a tree of order n is
the monomial of degree n divided by its tree factorial. -/
def exactCurve (t : FiniteRootedTree) : K[X] :=
  monomial (t.order : ℕ) (((t.factorial : ℕ) : K)⁻¹)

omit [CharZero K] in
theorem field_exact (t : FiniteRootedTree) :
    field (exactCurve (K:=K)) t =
      monomial ((t.order : ℕ)-1) (((t.forestFactorial : ℕ) : K)⁻¹) := by
  induction t with
  | leaf => simp [field]
  | butcherProduct t u ht hu =>
    rw [field, ht, exactCurve, monomial_mul_monomial]
    congr 1
    · simp only [order,PNat.add_coe]
      have := t.order.pos
      apply congrArg monomial
      omega
    · simp [forestFactorial, factorial, PNat.mul_coe, Nat.cast_mul, mul_inv_rev,
        mul_comm]

omit [CharZero K] in
theorem exactCurve_integral (t : FiniteRootedTree) :
    primitive (field (exactCurve (K:=K)) t) = exactCurve t := by
  rw [field_exact, primitive_monomial, exactCurve]
  have ho : (t.order : ℕ)-1+1 = (t.order : ℕ) := by have := t.order.pos; omega
  rw [ho]
  congr 1
  simp [factorial,PNat.mul_coe,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,mul_comm]

omit [CharZero K] in
theorem exactCurve_eval_one (t : FiniteRootedTree) :
    (exactCurve (K:=K) t).eval 1 = (((t.factorial : ℕ) : K)⁻¹) := by
  simp [exactCurve]

/-- Ordinary order is equivalent to exact endpoint values on the single
universal tree-coordinate polynomial field, tested through grade p. -/
theorem hasOrder_iff_endpoint {ι : Type*} [Fintype ι]
    (p : ℕ) (A : Matrix ι ι K) (b : ι → K) :
    HasOrder p A b ↔ ∀ t : FiniteRootedTree, t.order ≤ p →
      (b ⬝ᵥ fun i => field (fun u => (A.mulVec (Φ u A)) i) t) =
        (exactCurve (K:=K) t).eval 1 := by
  constructor
  · intro h t ht
    have he : (fun i => field (fun u => (A.mulVec (Φ u A)) i) t) = Φ t A := funext (field_stage A t)
    rw [he,exactCurve_eval_one, ← one_div]
    have hn : ((t.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.factorial.pos)
    apply (eq_div_iff hn).2
    simpa [div_eq_mul_inv,mul_comm] using h t ht
  · intro h t ht
    have he : (fun i => field (fun u => (A.mulVec (Φ u A)) i) t) = Φ t A := funext (field_stage A t)
    specialize h t ht
    rw [he,exactCurve_eval_one] at h
    rw [h,mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.factorial.pos)

end Exact
end
end RKResearch.Certified.Graded.TreeCoordinate
