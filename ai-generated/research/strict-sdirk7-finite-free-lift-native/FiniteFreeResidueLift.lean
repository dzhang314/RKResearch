module
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.FiniteFreeResidueLift

open Matrix Module
open scoped BigOperators Matrix

section Determinant

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι]

/-- The multiplication determinant belongs to the principal multiplication
ideal, with the multiplier given by the adjugate applied to the coordinates
of one. No field, domain, or invertible determinant is assumed. -/
theorem det_leftMul_multiple (b : Basis ι R A) (a : A) :
    ∃ x : A, a * x = algebraMap R A (Algebra.leftMulMatrix b a).det := by
  classical
  let M := Algebra.leftMulMatrix b a
  let x := b.equivFun.symm (M.adjugate *ᵥ b.repr (1 : A))
  have hx : (b.repr x : ι → R) = M.adjugate *ᵥ b.repr (1 : A) := by
    rw [← Basis.equivFun_apply]
    exact b.equivFun.apply_symm_apply _
  refine ⟨x, ?_⟩
  apply b.equivFun.injective
  simp only [Basis.equivFun_apply]
  change (b.repr (a * x) : ι → R) = b.repr (algebraMap R A M.det)
  calc
    (b.repr (a * x) : ι → R) = M *ᵥ b.repr x :=
      (Algebra.leftMulMatrix_mulVec_repr b a x).symm
    _ = M *ᵥ (M.adjugate *ᵥ b.repr (1 : A)) := by rw [hx]
    _ = (M * M.adjugate) *ᵥ b.repr (1 : A) := Matrix.mulVec_mulVec _ _ _
    _ = M.det • (b.repr (1 : A) : ι → R) := by
      rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = b.repr (algebraMap R A M.det) := by
      rw [show algebraMap R A M.det = M.det • (1 : A) by simp [Algebra.smul_def], map_smul]
      rfl

end Determinant

section Lift

variable {R S A B ι κ : Type*} [CommRing R] [CommRing S]
  [CommRing A] [CommRing B] [Algebra R A] [Algebra S B]
  [Fintype ι]

/-- Compatibility is given in the same finite standard basis before and
 after reduction. The residue algebra need not be reduced or a field. -/
def Compatible (ρ : R →+* S) (red : A →+* B) (b : Basis ι R A) (c : Basis ι S B) : Prop :=
  ∀ a i, ρ (b.repr a i) = c.repr (red a) i

/-- It suffices to check ordinary compatibility on base scalars and that the
 chosen basis vectors map to the corresponding residue basis vectors. -/
theorem compatible_of_basis_vectors (ρ : R →+* S) (red : A →+* B)
    (b : Basis ι R A) (c : Basis ι S B)
    (comm : ∀ x, red (algebraMap R A x) = algebraMap S B (ρ x))
    (vectors : ∀ i, red (b i) = c i) : Compatible ρ red b c := by
  classical
  intro a i
  let v : ι → S := fun j => ρ (b.repr a j)
  have hx : c.equivFun.symm v = red a := by
    rw [Basis.equivFun_symm_apply]
    have hs := congrArg red (b.sum_repr a)
    simpa only [v, map_sum, Algebra.smul_def, map_mul, comm, vectors] using hs
  have hv : (c.repr (red a) : ι → S) = v := by
    rw [← Basis.equivFun_apply, ← hx, LinearEquiv.apply_symm_apply]
  exact (congrFun hv i).symm

/-- Entrywise scalar surjectivity lifts arbitrary residue-algebra elements
in compatible finite bases. -/
theorem algebra_surjective (ρ : R →+* S) (red : A →+* B)
    (b : Basis ι R A) (c : Basis ι S B) (hρ : Function.Surjective ρ)
    (hcoord : Compatible ρ red b c) : Function.Surjective red := by
  classical
  intro y
  choose x hx using fun i : ι => hρ (c.equivFun y i)
  refine ⟨b.equivFun.symm x, ?_⟩
  apply c.equivFun.injective
  funext i
  rw [Basis.equivFun_apply, ← hcoord, ← Basis.equivFun_apply]
  simp only [LinearEquiv.apply_symm_apply]
  exact hx i

variable [DecidableEq ι]

/-- The norm of a lifted residue-one element reduces to one, by comparing
 the multiplication matrices in their actual compatible bases. -/
theorem reduce_norm_one (ρ : R →+* S) (red : A →+* B)
    (b : Basis ι R A) (c : Basis ι S B) (hcoord : Compatible ρ red b c)
    (a : A) (ha : red a = 1) : ρ (Algebra.leftMulMatrix b a).det = 1 := by
  classical
  have hb (j : ι) : red (b j) = c j := by
    apply c.repr.injective
    ext i
    rw [← hcoord]
    by_cases h : j = i <;> simp [Basis.repr_self, h]
  have hm : ρ.mapMatrix (Algebra.leftMulMatrix b a) = Algebra.leftMulMatrix c (red a) := by
    ext i j
    change ρ (Algebra.leftMulMatrix b a i j) = Algebra.leftMulMatrix c (red a) i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hcoord, map_mul, hb,
      Algebra.leftMulMatrix_eq_repr_mul]
  rw [ρ.map_det, hm, ha, map_one, Matrix.det_one]

variable [Fintype κ]

/-- Lift a residue unit-ideal certificate to a scalar in the original ideal
whose residue is one. This is the finite free arithmetic bridge: the base
ring is not assumed local, its residue need not be a field, and no good
reduction of a prospective common characteristic-zero point is needed. -/
theorem scalar_in_ideal_of_residue_span_top (ρ : R →+* S) (red : A →+* B)
    (b : Basis ι R A) (c : Basis ι S B) (hρ : Function.Surjective ρ)
    (hcoord : Compatible ρ red b c) (g : κ → A)
    (hunit : Ideal.span (Set.range fun i => red (g i)) = ⊤) :
    ∃ d : R, ρ d = 1 ∧ algebraMap R A d ∈ Ideal.span (Set.range g) := by
  classical
  have hone : (1 : B) ∈ Ideal.span (Set.range fun i => red (g i)) := by
    rw [hunit]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hone
  choose w hw using fun i : κ => algebra_surjective ρ red b c hρ hcoord (r i)
  let a : A := ∑ i, w i * g i
  have ha : red a = 1 := by simpa [a, hw] using hr
  have hmem : a ∈ Ideal.span (Set.range g) :=
    Ideal.mem_span_range_iff_exists_fun.mpr ⟨w, rfl⟩
  obtain ⟨x, hx⟩ := det_leftMul_multiple b a
  refine ⟨(Algebra.leftMulMatrix b a).det, reduce_norm_one ρ red b c hcoord a ha, ?_⟩
  rw [← hx, mul_comm]
  exact (Ideal.span (Set.range g)).mul_mem_left x hmem

/-- An evaluation to any ring in which a scalar with residue one cannot
vanish cannot kill all the chosen generators. In the characteristic-zero
application `R = ℤ_(p)`, and its standard evaluation in a characteristic-zero
field is injective, so `hnonzero` follows from `ρ 0 = 0 ≠ 1`. -/
theorem not_common_zero_of_residue_span_top {K : Type*} [CommRing K]
    (ρ : R →+* S) (red : A →+* B) (f : R →+* K) (eval : A →+* K)
    (b : Basis ι R A) (c : Basis ι S B) (hρ : Function.Surjective ρ)
    (hcoord : Compatible ρ red b c) (comm : ∀ r, eval (algebraMap R A r) = f r)
    (hnonzero : ∀ r, ρ r = 1 → f r ≠ 0) (g : κ → A)
    (hunit : Ideal.span (Set.range fun i => red (g i)) = ⊤) :
    ¬ ∀ i, eval (g i) = 0 := by
  classical
  intro hzero
  obtain ⟨d, hred, hmem⟩ := scalar_in_ideal_of_residue_span_top ρ red b c hρ hcoord g hunit
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  have h := congrArg eval hw
  rw [comm] at h
  have hz : f d = 0 := by simpa [hzero] using h.symm
  exact hnonzero d hred hz

/-- The common characteristic-zero case only needs injectivity of the base
scalar evaluation and a nontrivial residue ring. -/
theorem not_common_zero_of_residue_span_top_injective {K : Type*} [CommRing K] [Nontrivial S]
    (ρ : R →+* S) (red : A →+* B) (f : R →+* K) (eval : A →+* K)
    (b : Basis ι R A) (c : Basis ι S B) (hρ : Function.Surjective ρ)
    (hcoord : Compatible ρ red b c) (comm : ∀ r, eval (algebraMap R A r) = f r)
    (hf : Function.Injective f) (g : κ → A)
    (hunit : Ideal.span (Set.range fun i => red (g i)) = ⊤) :
    ¬ ∀ i, eval (g i) = 0 := by
  apply not_common_zero_of_residue_span_top ρ red f eval b c hρ hcoord comm _ g hunit
  intro r hr hzero
  have he : r = 0 := hf (by simpa using hzero)
  simp [he] at hr

end Lift

section QuadraticPencil

variable {A Row Eq : Type*} [CommRing A]

/-- Every ordered triple of coefficient rows supplies one integral minor.
It is convenient to include repeated triples; those minors are zero. -/
def pencilMinor (C : Row → Fin 3 → A) (j : Fin 3 → Row) : A :=
  C (j 0) 0 * (C (j 1) 1 * C (j 2) 2 - C (j 1) 2 * C (j 2) 1) -
    C (j 0) 1 * (C (j 1) 0 * C (j 2) 2 - C (j 1) 2 * C (j 2) 0) +
    C (j 0) 2 * (C (j 1) 0 * C (j 2) 1 - C (j 1) 1 * C (j 2) 0)

/-- The joint equations and all three-row minors of the quadratic pencil. -/
def pencilGenerators (sel : Eq → A) (C : Row → Fin 3 → A) : Eq ⊕ (Fin 3 → Row) → A :=
  Sum.elim sel (pencilMinor C)

/-- A common affine pencil parameter forces every three-row minor to
vanish; the first coefficient of `(1,t,t^2)` may not disappear. -/
theorem pencilMinor_eq_zero (C : Row → Fin 3 → A) (j : Fin 3 → Row) (t : A)
    (h : ∀ i, C i 0 + C i 1*t + C i 2*t^2 = 0) : pencilMinor C j = 0 := by
  let c := fun i : Fin 3 => C (j i)
  change c 0 0*(c 1 1*c 2 2-c 1 2*c 2 1) - c 0 1*(c 1 0*c 2 2-c 1 2*c 2 0) +
    c 0 2*(c 1 0*c 2 1-c 1 1*c 2 0) = 0
  calc
    _ = (c 1 1*c 2 2-c 1 2*c 2 1)*(c 0 0+c 0 1*t+c 0 2*t^2) +
      (c 2 1*c 0 2-c 2 2*c 0 1)*(c 1 0+c 1 1*t+c 1 2*t^2) +
      (c 0 1*c 1 2-c 0 2*c 1 1)*(c 2 0+c 2 1*t+c 2 2*t^2) := by ring
    _ = 0 := by simp only [c, h, mul_zero, add_zero]

/-- Native obstruction interface for an exact geometric residue certificate.
Assume the residue ideal generated by the joint equations and coefficient
minors is the unit ideal. Then no evaluation with an injective base map
can satisfy both the joint equations and the nine (or any finite number
of) quadratic pencil conditions. Denominator clearing may be done before
providing the coefficient rows. -/
theorem no_pencil_of_residue_span_top {R S B K ι : Type*} [CommRing R] [CommRing S]
    [CommRing B] [CommRing K] [Nontrivial S] [Algebra R A] [Algebra S B]
    [Fintype ι] [DecidableEq ι] [Fintype Eq] [Fintype Row]
    (ρ : R →+* S) (red : A →+* B) (f : R →+* K) (eval : A →+* K)
    (b : Basis ι R A) (c : Basis ι S B) (hρ : Function.Surjective ρ)
    (hcoord : Compatible ρ red b c) (comm : ∀ r, eval (algebraMap R A r) = f r)
    (hf : Function.Injective f) (sel : Eq → A) (C : Row → Fin 3 → A)
    (hunit : Ideal.span (Set.range fun i => red (pencilGenerators sel C i)) = ⊤) :
    ¬ ∃ t : K, (∀ i, eval (sel i) = 0) ∧
      ∀ i, eval (C i 0) + eval (C i 1)*t + eval (C i 2)*t^2 = 0 := by
  classical
  intro ⟨t, hs, hC⟩
  apply not_common_zero_of_residue_span_top_injective ρ red f eval b c hρ hcoord comm hf
    (pencilGenerators sel C) hunit
  rintro (i | j)
  · exact hs i
  · simpa only [pencilGenerators, Sum.elim_inr, pencilMinor, map_sub, map_mul, map_add] using
      pencilMinor_eq_zero (fun i k => eval (C i k)) j t hC

end QuadraticPencil

#print axioms det_leftMul_multiple
#print axioms scalar_in_ideal_of_residue_span_top
#print axioms not_common_zero_of_residue_span_top_injective
#print axioms no_pencil_of_residue_span_top

end RKResearch.FiniteFreeResidueLift
end
