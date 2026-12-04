module

public import RKCert.ReviewedNative.ValuationPrimeResidueIngress
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section
namespace RKResearch.Certified.ValuationPrimeResidue

open Polynomial

/-- The residue field of a valuation ring of an algebraically closed
field is itself algebraically closed. Monic lifts suffice. -/
theorem residue_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) : IsAlgClosed (IsLocalRing.ResidueField V) := by
  apply IsAlgClosed.of_exists_root
  intro p pm irreducible
  let ρ := IsLocalRing.residue V
  have pl : p∈Polynomial.lifts ρ := (Polynomial.mem_lifts p).mpr
    (Polynomial.map_surjective ρ (IsLocalRing.residue_surjective (R:=V)) p)
  obtain ⟨q,mq,dq,monic⟩ := Polynomial.lifts_and_degree_eq_and_monic pl pm
  have nonconstant : q.degree≠0 := by
    rw [dq]
    exact ne_of_gt (degree_pos_of_irreducible irreducible)
  obtain ⟨a,ha⟩ := (monic_splits V monic).exists_eval_eq_zero nonconstant
  exact ⟨ρ a,by rw [←mq,eval_map_apply,ha,map_zero]⟩

universe u

/-- A prime-place obstruction for a system of integral equations and
nonvanishing conditions excludes it over any characteristic-zero field.
The original parameters are embedded into a valued overfield, never
reduced without first checking their integrality. -/
theorem no_solution_of_prime_place {ι E N : Type*} {p : ℕ} (prime : p.Prime)
    (equations : E → MvPolynomial ι ℤ) (guards : N → MvPolynomial ι ℤ)
    (exclude : ∀ (L : Type u) [Field L] [CharZero L] [IsAlgClosed L]
      (V : ValuationSubring L), CharP (IsLocalRing.ResidueField V) p → ∀ x : ι → L,
      (∀e,(equations e).eval₂ (Int.castRingHom L) x=0) →
      (∀n,(guards n).eval₂ (Int.castRingHom L) x≠0) → False)
    {K : Type u} [Field K] [CharZero K] (x : ι → K)
    (zero : ∀e,(equations e).eval₂ (Int.castRingHom K) x=0)
    (live : ∀n,(guards n).eval₂ (Int.castRingHom K) x≠0) : False := by
  let L := AlgebraicClosure K
  let i : K →+* L := algebraMap K L
  obtain ⟨V,atPrime⟩ := exists_prime_residue (K:=L) prime
  have cast : i.comp (Int.castRingHom K)=Int.castRingHom L := by
    apply RingHom.ext
    intro z
    simp
  have read (P : MvPolynomial ι ℤ) :
      i (P.eval₂ (Int.castRingHom K) x)=P.eval₂ (Int.castRingHom L) (i ∘ x) := by
    rw [MvPolynomial.eval₂_comp_left,cast]
  apply exclude L V atPrime (i ∘ x)
  · intro e
    rw [←read,zero,map_zero]
  · intro n bad
    apply live n
    apply i.injective
    rw [read,bad,map_zero]

end RKResearch.Certified.ValuationPrimeResidue
