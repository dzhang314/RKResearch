module

public import RKCert.ReviewedNative.DIRK13HermiteOrder
public import RKCert.ReviewedNative.DIRK11GhostMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! The physical three-copy scalar support of the eighteenth-row fold.
No assertion of positive mass or distinct new sites is used. -/
namespace RKResearch.Certified.Graded.DIRK13Hermite

open Polynomial
open scoped Polynomial Matrix
open DualMoment11.Jacobi (primitive primitive_monomial by_monomials)

noncomputable def ev {α : Type*} (c : α → ℝ) : ℝ[X] →ₗ[ℝ] (α → ℝ) where
  toFun f i := f.eval (c i)
  map_add' _ _ := by ext i; exact eval_add
  map_smul' _ _ := by ext i; simp [eval_smul]

@[simp] theorem ev_fun {α : Type*} (c : α → ℝ) (f : ℝ[X]) (i : α) :
    ev c f i=f.eval (c i) := rfl

@[simp] theorem ev_pow {α : Type*} (c : α→ℝ) (k : ℕ) : ev c (X^k)=c^k := by
  ext i
  simp

noncomputable def copyHull (a b c : ℝ) : ℝ[X] := (X-C a)*(X-C b)*(X-C c)

theorem hull_monic (a b c : ℝ) : (copyHull a b c).Monic :=
  ((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c)

theorem hull_degree (a b c : ℝ) : (copyHull a b c).natDegree=3 := by
  rw [copyHull, ((monic_X_sub_C a).mul (monic_X_sub_C b)).natDegree_mul (monic_X_sub_C c),
    (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b)]
  simp

private theorem eval_factor_zero {x y : ℝ} (h : x≠y) (f : ℝ[X])
    (hz : ((X-C y)*f).eval x=0) : f.eval x=0 := by
  simp only [eval_mul,eval_sub,eval_X,eval_C] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

/-- The genuine copy roots give an actual polynomial quotient, with no
assumption on any of the later weighted or repeated stage clocks. -/
theorem hull_factor {a b c : ℝ} (hba : b≠a) (hca : c≠a) (hcb : c≠b)
    {f : ℝ[X]} (ha : f.eval a=0) (hb : f.eval b=0) (hc : f.eval c=0) :
    ∃ q : ℝ[X], f=copyHull a b c*q ∧ q.natDegree≤f.natDegree-3 := by
  obtain ⟨q1,e1⟩ := (dvd_iff_isRoot.mpr (show f.IsRoot a from ha))
  have qb : q1.eval b=0 := eval_factor_zero hba q1 (e1 ▸ hb)
  have qc : q1.eval c=0 := eval_factor_zero hca q1 (e1 ▸ hc)
  obtain ⟨q2,e2⟩ := (dvd_iff_isRoot.mpr (show q1.IsRoot b from qb))
  have rc : q2.eval c=0 := eval_factor_zero hcb q2 (e2 ▸ qc)
  obtain ⟨q,e3⟩ := (dvd_iff_isRoot.mpr (show q2.IsRoot c from rc))
  have e : f=copyHull a b c*q := by rw [e1,e2,e3,copyHull]; simp only [mul_assoc]
  refine ⟨q,e,?_⟩
  by_cases q0 : q=0
  · simp [q0]
  · rw [e,(hull_monic a b c).natDegree_mul' q0,hull_degree]
    omega

section Pair
variable {ν : Type*} [Fintype ν]

/-- Paid literal scalar projections. The G pair is local with zero pooled
mass; the spread H has its seven signed B-moments. -/
structure CopyPay (c G H y : ν→ℝ) (a b d : ℝ) where
  ba : b≠a
  da : d≠a
  db : d≠b
  reflect : y=1-c
  localG : ∀ f : ℝ[X], row G (ev c f)=0
  spread : ∀ j≤6, row H (ev c (copyHull a b d*X^j))=0

private theorem rowSwap (v w : ν→ℝ) : row v w=row w v := by
  simp only [row_apply,dotProduct_comm]

private theorem bySpan {v : ν→ℝ} {S : Set (ν→ℝ)} {z : ν→ℝ}
    (hz : z∈Submodule.span ℝ S) (h : ∀ w∈S, row w v=0) : row z v=0 := by
  have incl : Submodule.span ℝ S ≤ (row v).ker := by
    apply Submodule.span_le.mpr
    intro w hw
    change row v w=0
    rw [rowSwap]
    exact h w hw
  rw [rowSwap]
  exact incl hz

private theorem reflPowDeg (k : ℕ) : ((1-X)^k : ℝ[X]).natDegree ≤ k := by
  have h : (1-X : ℝ[X]).natDegree≤1 := by
    have a : (1 : ℝ[X]).natDegree≤1 := by simp
    have b : (X : ℝ[X]).natDegree≤1 := by simp
    simpa only [max_self] using natDegree_sub_le_of_le a b
  simpa only [mul_one] using natDegree_pow_le_of_le k h

namespace CopyPay
variable {c G H y : ν→ℝ} {a b d : ℝ} (P : CopyPay c G H y a b d)
include P

theorem Hpoly (q : ℝ[X]) (h : q.natDegree≤6) :
    row H (ev c (copyHull a b d*q))=0 := by
  let L : ℝ[X] →ₗ[ℝ] ℝ := (row H).comp ((ev c).comp (LinearMap.mulLeft ℝ (copyHull a b d)))
  have res : L q=(0:ℝ[X] →ₗ[ℝ] ℝ) q := by
    apply by_monomials (n:=7) _ q (by omega)
    intro j hj
    exact P.spread j (by omega)
  exact res

theorem Hclock (q : ℝ[X]) (k : ℕ) (h : q.natDegree+k≤6) :
    row (y^k*H) (ev c (copyHull a b d*q))=0 := by
  have eq : row (y^k*H) (ev c (copyHull a b d*q)) =
      row H (ev c (copyHull a b d*((1-X)^k*q))) := by
    rw [row_apply,row_apply,dotProduct,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp only [P.reflect,ev_fun,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,
      eval_mul,eval_sub,eval_pow,eval_one,eval_X]
    ring
  rw [eq]
  apply P.Hpoly
  have h' := natDegree_mul_le_of_le (p:=(1-X)^k) (q:=q) (reflPowDeg k) (le_refl _)
  exact h'.trans (by omega)

/-- Every high excess polynomial of the paid degree vanishing at the
three old copy clocks is silent to the corresponding native probe. -/
theorem kill {n : ℕ} (hn : 6≤n) {f : ℝ[X]} (hf : f.natDegree≤n)
    (ha : f.eval a=0) (hb : f.eval b=0) (hd : f.eval d=0)
    {z : ν→ℝ} (hz : z∈probes G H y n) : row z (ev c f)=0 := by
  by_cases large : 10≤n
  · rw [probes_large _ _ _ _ large,Submodule.mem_bot] at hz
    rw [hz]
    simp
  obtain ⟨q, form, deg⟩ := hull_factor P.ba P.da P.db ha hb hd
  have ah : ∀ k : ℕ, k+(n-3)≤6 → row (y^k*H) (ev c f)=0 := by
    intro k hk
    rw [form]
    exact P.Hclock q k (by omega)
  interval_cases n
  · apply bySpan (show z∈P6 G H y from hz)
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with e|e|e|e|e <;> subst z
    · exact P.localG f
    · simpa only [pow_zero,one_mul] using ah 0 (by decide)
    · simpa only [pow_one] using ah 1 (by decide)
    · exact ah 2 (by decide)
    · exact ah 3 (by decide)
  · apply bySpan (show z∈P7 G H y from hz)
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with e|e|e <;> subst z
    · exact P.localG f
    · simpa only [pow_zero,one_mul] using ah 0 (by decide)
    · simpa only [pow_one] using ah 1 (by decide)
  · apply bySpan (show z∈P8 G H from hz)
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with e|e <;> subst z
    · exact P.localG f
    · simpa only [pow_zero,one_mul] using ah 0 (by decide)
  · apply bySpan (show z∈P9 G from hz)
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact P.localG f

end CopyPay
end Pair

section Beta
variable {ι : Type*} [Fintype ι]

theorem Jpow (k : ℕ) : primitive (X^k : ℝ[X])=((k+1:ℕ):ℝ)⁻¹ • X^(k+1) := by
  have e : monomial k (1:ℝ)=X^k := by
    rw [←C_mul_X_pow_eq_monomial,C_1,one_mul]
  rw [←e,primitive_monomial,mul_one,←C_mul_X_pow_eq_monomial,←smul_eq_C_mul]

/-- Native scalar primitive integration by parts for the actual
full-array degree-five decoder, with the degree-twelve budget. -/
theorem scalarPrimitiveIBP (A : Matrix ι ι ℝ) (b : ι→ℝ)
    (quad : RKResearch.HasQuadratureOrder 13 b (nodes A))
    (j : ℕ) (hj : j≤5) (p : ℝ[X]) (hp : p.natDegree≤5) :
    row (moment A b j) (ev (nodes A) (primitive p)) =
      ((j+1:ℕ):ℝ)⁻¹*row (moment A b (j+1)) (ev (nodes A) p) := by
  let L := (row (moment A b j)).comp ((ev (nodes A)).comp primitive)
  let R := ((j+1:ℕ):ℝ)⁻¹ • ((row (moment A b (j+1))).comp (ev (nodes A)))
  have e : L p=R p := by
    apply by_monomials (n:=6) _ p (by omega)
    intro k hk
    change row (moment A b j) (ev (nodes A) (primitive (X^k))) =
      ((j+1:ℕ):ℝ)⁻¹*row (moment A b (j+1)) (ev (nodes A) (X^k))
    rw [Jpow,map_smul,map_smul,smul_eq_mul,ev_pow,ev_pow]
    have h := mixed13 A b quad j k (by omega)
    have k0 : ((k+1:ℕ):ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    have j0 : ((j+1:ℕ):ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    simpa only [mul_comm] using h.symm
  exact e

end Beta
end RKResearch.Certified.Graded.DIRK13Hermite

#print axioms RKResearch.Certified.Graded.DIRK13Hermite.CopyPay.kill
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.scalarPrimitiveIBP
