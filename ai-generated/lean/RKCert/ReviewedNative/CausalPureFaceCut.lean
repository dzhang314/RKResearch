module

public import RKCert.NodalPrimitive
public import RKCert.ReviewedNative.Chronological.TriangularKernelSupport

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
