module

public import RKCert.NodalPrimitive
public import RKCert.ReviewedNative.Chronological.TriangularKernelSupport
public import RKCert.ReviewedNative.GradedDefects

import Mathlib.Algebra.Algebra.Bilinear
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Paid polynomial faces of a strict causal primitive

A pure input vanishes before one actual row and a mark vanishes
after it. The paid polynomial read of the strict primitive is zero,
irrespective of signs, repeated clocks or pooled masses.
-/

namespace RKResearch.Certified.CausalPureFace

open Polynomial Matrix
open Graded.Chronological (dot_mulVec_eq_zero_of_cut)
open scoped Matrix

noncomputable section

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

/-- Formal integration from zero, minus the identity. -/
def primitiveMinusId : K[X] →ₗ[K] K[X] :=
  RKCert.Endpoint.formalPrimitiveLinear - LinearMap.id

/-- The only payment interface: one strict primitive between an
input clock power of degree j and an output clock mark of degree i.
No observability, clock-count, or positivity assumption is made. -/
def PrimitivePaidThrough (N : Matrix ι ι K) (q c : ι → K) (M : K[X] →ₗ[K] K)
    (cap : ℕ) : Prop :=
  ∀ i j : ℕ, i+j+1≤cap →
    (fun a => q a*c a^i) ⬝ᵥ N.mulVec (fun a => c a^j) =
      M (X^i * primitiveMinusId (X^j))

private def actualRead (N : Matrix ι ι K) (q c : ι → K) :
    K[X] →ₗ[K] K[X] →ₗ[K] K :=
  (dotProductBilin K K).compl₁₂ (LinearMap.pi (fun i => q i • leval (c i)))
    (N.mulVecLin.comp (LinearMap.pi (fun i => leval (c i))))

private def modelRead (M : K[X] →ₗ[K] K) : K[X] →ₗ[K] K[X] →ₗ[K] K :=
  ((LinearMap.mul K (K[X])).compl₁₂ LinearMap.id primitiveMinusId).compr₂ M

omit [CharZero K] in
private theorem linear_eq_of_pow {V : Type*} [AddCommMonoid V] [Module K V]
    (f g : K[X] →ₗ[K] V) (P : K[X])
    (h : ∀ n≤P.natDegree, f (X^n)=g (X^n)) : f P=g P := by
  conv_lhs => { rw [P.as_sum_range_C_mul_X_pow] }
  conv_rhs => { rw [P.as_sum_range_C_mul_X_pow] }
  simp only [← Polynomial.smul_eq_C_mul, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Extend from the paid powers to any mark and pure input fitting
the same total degree. This does not posit a decoder on physical words. -/
theorem markedPrimitive_read {N : Matrix ι ι K} {q c : ι → K} {M : K[X] →ₗ[K] K}
    {cap : ℕ} (paid : PrimitivePaidThrough N q c M cap)
    (mark F : K[X]) (degree : mark.natDegree+F.natDegree+1≤cap) :
    (fun a => q a*mark.eval (c a)) ⬝ᵥ N.mulVec (fun a => F.eval (c a)) =
      M (mark * primitiveMinusId F) := by
  change actualRead N q c mark F = modelRead M mark F
  apply linear_eq_of_pow (actualRead N q c |>.flip F) (modelRead M |>.flip F) mark
  intro i hi
  change actualRead N q c (X^i) F = modelRead M (X^i) F
  apply linear_eq_of_pow (actualRead N q c (X^i)) (modelRead M (X^i)) F
  intro j hj
  change (fun a => q a*(X^i : K[X]).eval (c a)) ⬝ᵥ
      N.mulVec (fun a => (X^j : K[X]).eval (c a)) = M (X^i*primitiveMinusId (X^j))
  simpa only [eval_pow,eval_X] using paid i j (by omega)

omit [CharZero K] in
/-- The same cut works for a general physical source once its actual
marked read is paid. It need not be a literal polynomial evaluation. -/
theorem paidFace_of_cut [LinearOrder ι] {N : Matrix ι ι K} {q c : ι → K}
    (mark : K[X]) (source : ι → K) {target : K}
    (paid : (fun i => q i * mark.eval (c i)) ⬝ᵥ N.mulVec source = target)
    (pivot : ι) (lower : ∀ i j, i < j → N i j = 0) (diag : N pivot pivot = 0)
    (earlier : ∀ i, i < pivot → source i = 0)
    (later : ∀ i, pivot < i → mark.eval (c i) = 0) : target = 0 :=
  paid.symm.trans (dot_mulVec_eq_zero_of_cut lower diag
    (fun i hi => by rw [later i hi,mul_zero]) earlier)

/-- The actual cut gives an exact model face. Only the cut diagonal of
N must vanish; in a unit diagonal chart N is the strict primitive L−I. -/
theorem pureFace_of_cut [LinearOrder ι] {N : Matrix ι ι K} {q c : ι → K} {M : K[X] →ₗ[K] K}
    {cap : ℕ} (paid : PrimitivePaidThrough N q c M cap)
    (mark F : K[X]) (degree : mark.natDegree+F.natDegree+1≤cap) (pivot : ι)
    (lower : ∀ i j, i < j → N i j = 0) (diag : N pivot pivot = 0)
    (earlier : ∀ i, i < pivot → F.eval (c i) = 0)
    (later : ∀ i, pivot < i → mark.eval (c i) = 0) :
    M (mark * primitiveMinusId F)=0 :=
  paidFace_of_cut mark (fun i => F.eval (c i))
    (markedPrimitive_read paid mark F degree) pivot lower diag earlier later

/-- Clock sets specify which labels can occur strictly before and
strictly after the cut, without assigning any order to their values.
The sets may overlap and physical copies are not removed. -/
theorem clockSetFace_of_cut [LinearOrder ι] {N : Matrix ι ι K} {q c : ι → K} {M : K[X] →ₗ[K] K}
    {cap : ℕ} (paid : PrimitivePaidThrough N q c M cap)
    (past future : Finset K) (degree : future.card+past.card+1≤cap) (pivot : ι)
    (lower : ∀ i j, i < j → N i j = 0) (diag : N pivot pivot = 0)
    (earlier : ∀ i, i < pivot → c i ∈ past)
    (later : ∀ i, pivot < i → c i ∈ future) :
    M (RKCert.Endpoint.nodalHull future * primitiveMinusId (RKCert.Endpoint.nodalHull past))=0 :=
  pureFace_of_cut paid _ _ (by simpa only [RKCert.Endpoint.natDegree_nodalHull] using degree)
    pivot lower diag
    (fun i hi => RKCert.Endpoint.nodalHull_eval_of_mem (S:=past) (earlier i hi))
    (fun i hi => RKCert.Endpoint.nodalHull_eval_of_mem (S:=future) (later i hi))

end

end RKResearch.Certified.CausalPureFace

namespace RKResearch.Certified.CausalPureFace.Rooted

open Polynomial Matrix RKResearch.Certified.Graded
open scoped Polynomial Matrix

noncomputable section

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

/-- Evaluate a polynomial at the actual tableau clocks, with the literal unit seed. -/
private def stagePoly (A : Matrix ι ι K) : K[X] →ₗ[K] (ι → K) :=
  LinearMap.pi fun i => leval (nodes A i)

omit [CharZero K] in
private theorem formalPrimitive_pow (n : ℕ) :
    RKCert.Endpoint.formalPrimitive (X ^ n : K[X]) = (n + 1 : K)⁻¹ • (X ^ (n + 1)) := by
  simp [RKCert.Endpoint.formalPrimitive, ← smul_X_eq_monomial, div_eq_mul_inv]

/-- Formal primitive discrepancy in the existing rooted zero-model space. -/
theorem polynomialPrimitive_mem (A : Matrix ι ι K) (p : K[X]) {j : ℕ}
    (degree : p.natDegree ≤ j) :
    mat A (fun i => p.eval (nodes A i)) -
        (fun i => (RKCert.Endpoint.formalPrimitive p).eval (nodes A i)) ∈
      zeroSpace A (j+1) := by
  let D : K[X] →ₗ[K] (ι → K) :=
    (mat A).comp (stagePoly A) - (stagePoly A).comp RKCert.Endpoint.formalPrimitiveLinear
  change D p ∈ zeroSpace A (j+1)
  rw [p.as_sum_range_C_mul_X_pow]
  simp only [← Polynomial.smul_eq_C_mul, map_sum, map_smul]
  apply Submodule.sum_mem
  intro n hn
  apply (zeroSpace A (j+1)).smul_mem
  have h := monomialStageDefect_mem A n
  have hcast : (n+1 : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have ha : mat A (fun i => nodes A i ^ n) -
      (n + 1 : K)⁻¹ • (fun i => nodes A i ^ (n + 1)) ∈ zeroSpace A (n+1) := by
    apply ((zeroSpace A (n+1)).smul_mem_iff_of_isUnit hcast.isUnit).mp
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hcast, one_smul]
    change ((n+1 : ℕ) : K) • mat A (fun i => nodes A i ^ n) -
      (fun i => nodes A i ^ (n+1)) ∈ zeroSpace A (n+1) at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  apply zeroSpace_mono A (j := n+1) (by have := Finset.mem_range.mp hn; omega) _
  change mat A (stagePoly A (X^n)) -
    stagePoly A (RKCert.Endpoint.formalPrimitive (X^n)) ∈ zeroSpace A (n+1)
  rw [formalPrimitive_pow, map_smul]
  change mat A (fun i => (X^n : K[X]).eval (nodes A i)) -
    (n+1 : K)⁻¹ • (fun i => (X^(n+1) : K[X]).eval (nodes A i)) ∈ zeroSpace A (n+1)
  simpa only [eval_pow, eval_X] using ha

/-- Applying the strict primitive (L-I) applies (J-I) to the scalar
model, with the residual paid in the next actual rooted grade. -/
private theorem shiftedPrimitive_model_mem [DecidableEq ι] (L : Matrix ι ι K) (f : ι → K)
    (p : K[X]) {j : ℕ} (degree : p.natDegree ≤ j)
    (paid : f - (fun i => p.eval (nodes L i)) ∈ zeroSpace L j) :
    (L - 1).mulVec f -
        (fun i => (RKCert.Endpoint.formalPrimitive p - p).eval (nodes L i)) ∈
      zeroSpace L (j+1) := by
  have advance := mat_zeroSpace_charZero L j paid
  have low := zeroSpace_mono L (Nat.le_succ j) paid
  have prim := polynomialPrimitive_mem L p degree
  change (L - 1).mulVec f -
    stagePoly L (RKCert.Endpoint.formalPrimitive p - p) ∈ zeroSpace L (j+1)
  rw [sub_mulVec, one_mulVec, map_sub]
  change mat L f - f - (stagePoly L (RKCert.Endpoint.formalPrimitive p) - stagePoly L p) ∈
    zeroSpace L (j+1)
  change mat L (f - stagePoly L p) ∈ zeroSpace L (j+1) at advance
  change f - stagePoly L p ∈ zeroSpace L (j+1) at low
  change mat L (stagePoly L p) - stagePoly L (RKCert.Endpoint.formalPrimitive p) ∈
    zeroSpace L (j+1) at prim
  convert (zeroSpace L (j+1)).add_mem ((zeroSpace L (j+1)).sub_mem advance low) prim using 1
  rw [map_sub]
  abel

private theorem shiftedPrimitive_natDegree_le (p : K[X]) :
    (RKCert.Endpoint.formalPrimitive p - p).natDegree ≤ p.natDegree+1 :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le (RKCert.Endpoint.natDegree_formalPrimitive_le p) (Nat.le_succ _))

omit [CharZero K] in
private theorem strict_mulVec_delays_prefix {m b : ℕ} {N : Matrix (Fin m) (Fin m) K}
    (strict : ∀ i l, i ≤ l → N i l = 0) {f : Fin m → K}
    (hz : ∀ i : Fin m, i.val < b → f i = 0) :
    ∀ i : Fin m, i.val < b+1 → N.mulVec f i = 0 := by
  intro i hi
  rw [← single_one_dotProduct i (N.mulVec f)]
  exact Graded.Chronological.dot_mulVec_eq_zero_of_cut
    (fun r c h => strict r c h.le) (strict i i le_rfl)
    (fun l h => Pi.single_eq_of_ne (ne_of_gt h) _)
    (fun l h => hz l (by
      have hv : l.val < i.val := h
      omega))

private theorem shift_iterate_paid [DecidableEq ι] (L : Matrix ι ι K) {f : ι → K} {p : K[X]} {j : ℕ}
    (degree : p.natDegree ≤ j)
    (paid : f - (fun i => p.eval (nodes L i)) ∈ zeroSpace L j) (k : ℕ) :
    ((L - 1).mulVec)^[k] f -
      (fun i => (((⇑(primitiveMinusId : K[X] →ₗ[K] K[X]))^[k]) p).eval (nodes L i)) ∈
        zeroSpace L (j+k) := by
  have help : ((⇑(primitiveMinusId : K[X] →ₗ[K] K[X]))^[k] p).natDegree ≤ j+k ∧
    ((L - 1).mulVec)^[k] f -
      (fun i => (((⇑(primitiveMinusId : K[X] →ₗ[K] K[X]))^[k]) p).eval (nodes L i)) ∈
        zeroSpace L (j+k) := by
    induction k with
    | zero => simpa only [Function.iterate_zero_apply, Nat.add_zero] using And.intro degree paid
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.add_succ]
      exact ⟨(shiftedPrimitive_natDegree_le _).trans (Nat.succ_le_succ ih.1),
        shiftedPrimitive_model_mem L _ _ ih.1 ih.2⟩
  exact help.2

/-- A vanishing physical prefix buys one causal slot per strict application.
At a stage where the paid residual grade is clean, its iterated scalar
model must vanish as well. Clock coincidence is irrelevant. -/
theorem iteratedScalar_eq_zero_at_paidClean
    {m : ℕ} (L : Matrix (Fin m) (Fin m) K) {f : Fin m → K} {p : K[X]}
    {j b : ℕ} (k : ℕ) (degree : p.natDegree ≤ j)
    (paid : f - (fun i => p.eval (nodes L i)) ∈ zeroSpace L j)
    (strict : ∀ i l, i ≤ l → (L - 1) i l = 0)
    (hz : ∀ i : Fin m, i.val < b → f i = 0) (i : Fin m) (hi : i.val < b+k)
    (clean : ∀ z ∈ zeroSpace L (j+k), z i = 0) :
    ((⇑(primitiveMinusId : K[X] →ₗ[K] K[X]))^[k] p).eval (nodes L i) = 0 := by
  have carried : ∀ (r : ℕ) (l : Fin m), l.val < b+r → ((L-1).mulVec)^[r] f l = 0 := by
    intro r
    induction r with
    | zero => simpa only [Function.iterate_zero_apply, Nat.add_zero] using hz
    | succ r ih =>
      simp only [Function.iterate_succ_apply', Nat.add_succ]
      exact strict_mulVec_delays_prefix strict ih
  have read := clean _ (shift_iterate_paid L degree paid k)
  change (((L - 1).mulVec)^[k] f) i -
    ((⇑(primitiveMinusId : K[X] →ₗ[K] K[X]))^[k] p).eval (nodes L i) = 0 at read
  rwa [carried k i hi, zero_sub, neg_eq_zero] at read

end
end RKResearch.Certified.CausalPureFace.Rooted
