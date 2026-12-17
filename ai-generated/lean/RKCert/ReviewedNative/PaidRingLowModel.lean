module

public import RKCert.ReviewedNative.PaidRingMomentDecoder
import RKCert.ReviewedNative.PaidHullMoments
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Uniqueness of a paid low-degree scalar model over a ring -/

namespace RKResearch.Certified.PaidRingMomentDecoder

open ParametricNodalMoments
open scoped Matrix

variable {R : Type*} [CommRing R]

/-- The square scalar moment block has no samples and is injective
over the actual ring. Only its residue-field Hilbert blocks are
tested; a single left inverse lifts to the original ring. -/
theorem paid_low_model_injective {p q : Nat}
    (paid : IsUnit (p.factorial : R)) (cap : 2*q+1 ≤ p) :
    Function.Injective
      (scalarBank paid q (q+1) (fun e : Empty => e.elim : Empty → R)).mulVec := by
  classical
  let x : Empty → R := fun e => e.elim
  let M := scalarBank paid q (q+1) x
  have fiber (I : Ideal R) (hI : I.IsMaximal) :
      Function.Injective ((M.map (Ideal.Quotient.mk I)).mulVec) := by
    let _ := @Ideal.Quotient.field R _ I hI
    let f := Ideal.Quotient.mk I
    have paid' : IsUnit (p.factorial : R ⧸ I) := by
      simpa only [map_natCast] using paid.map f
    change Function.Injective ((scalarBank paid q (q+1) x).map f).mulVec
    rw [scalarBank_map_field f paid (by omega)]
    let H := MixedMomentSampleDecoder.scalarBank q (q+1) (f ∘ x)
    apply (injective_iff_map_eq_zero H.mulVecLin).mpr
    intro a dead
    apply paid_shiftedHilbert_kernel (r:=q) (m:=p) 1 (by decide) cap
      (fun _ pos lift => natCast_ne_zero_of_paid_factorial paid'.ne_zero pos lift)
    intro i
    have h : (∑ j : Fin (q+1), H (Sum.inl i) j * a j) = 0 :=
      congrFun dead (Sum.inl i)
    simpa only [H, MixedMomentSampleDecoder.scalarBank, Sum.elim_inl,
      one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using h
  obtain ⟨L, leftInv⟩ := ResidueMatrixSplit.exists_leftInverse_of_residue_injective M fiber
  intro a b agree
  change M *ᵥ a = M *ᵥ b at agree
  have hit := congrArg L.mulVec agree
  simpa only [Matrix.mulVec_mulVec, leftInv, Matrix.one_mulVec] using hit

/-- A physical stage column cannot have two degree-at-most-q coefficient
vectors with the same paid scalar moments. No field or sign assumption
is imposed on the ring, stages, or weights. -/
theorem actual_low_model_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : Nat} (paid : IsUnit (p.factorial : R)) (cap : 2*q+1 ≤ p)
    {A : Matrix ι ι R} {b v : ι → R} {a c : Fin (q+1) → R}
    (ha : actualBank (q+1) A b (fun e : Empty => e.elim : Empty → ι) *ᵥ v =
      scalarBank paid q (q+1) (fun e : Empty => e.elim : Empty → R) *ᵥ a)
    (hc : actualBank (q+1) A b (fun e : Empty => e.elim : Empty → ι) *ᵥ v =
      scalarBank paid q (q+1) (fun e : Empty => e.elim : Empty → R) *ᵥ c) :
    a = c :=
  paid_low_model_injective paid cap (ha.symm.trans hc)

end RKResearch.Certified.PaidRingMomentDecoder
