module

public import RKCert.ReviewedNative.PaidIntegerRankRepair
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Genuine paid observation banks with one spare integer sample -/

namespace RKResearch.Certified.PaidRingMomentDecoder

open FiniteRootedTree TwoDonorDense MatrixEvaluationRank PaidIntegerRankRepair
open Module
open scoped Matrix

variable {R : Type*} [CommRing R]

private noncomputable def momentOnly {p : ℕ} (paid : IsUnit (p.factorial : R)) (q r : ℕ) :
    Matrix (Fin r) (Fin (q+1)) R :=
  (scalarBank paid q r (fun _ : Fin 0 => 0)).submatrix Sum.inl id

private theorem momentOnly_map_rank {K : Type*} [Field K] (f : R →+* K) {p q r : ℕ}
    (paid : IsUnit (p.factorial : R)) (rows : r≤q) (cap : q+(r+1)≤p) :
    ((momentOnly paid q (r+1)).map f).rank = r+1 := by
  have payK : IsUnit (p.factorial : K) := by simpa only [map_natCast] using paid.map f
  obtain ⟨pick,inj⟩ := exists_paid_grid_bank_completion payK rows cap
  let B := MixedMomentSampleDecoder.scalarBank q (r+1) (fun i => ((pick i).val : K))
  have inj' : Function.Injective B.mulVecLin := inj
  have allRank : B.rank = q+1 := by
    change finrank K (LinearMap.range B.mulVecLin) = q+1
    rw [LinearMap.finrank_range_of_inj inj', Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have all : LinearIndependent K B.row := independent_rows_of_rank_height B (by
    rw [allRank, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega)
  have fromLeft : LinearIndependent K (B.submatrix Sum.inl id).row :=
    all.comp _ Sum.inl_injective
  have same : (momentOnly paid q (r+1)).map f = B.submatrix Sum.inl id := by
    ext i j
    exact congrFun (congrFun (scalarBank_map_field f paid cap (fun _ : Fin 0 => 0)) (Sum.inl i)) j
  rw [same, fromLeft.rank_matrix, Fintype.card_fin]

/-- The actual paid moment rows have full row rank before any samples.
The rank repair therefore gives an integral clock list of length h+1,
and one literal left inverse, in the factorial localization. -/
theorem exists_factorialLocalization_oneSpare_bank {p q r : ℕ} (rows : r≤q) (cap : q+(r+1)≤p) :
    let AP := FactorialLocalization p
    ∃ x : Fin (q-r+1) → ℤ,
      ∃ L : Matrix (Fin (q+1)) (Fin (r+1) ⊕ Fin (q-r+1)) AP,
        L * scalarBank (factorialLocalization_paid p) q (r+1) (fun i => (x i : AP)) = 1 := by
  let AP := FactorialLocalization p
  let paid := factorialLocalization_paid p
  have payQ : IsUnit (p.factorial : ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
  let f := factorialLocalization_toPaid payQ
  let M := momentOnly paid q (r+1)
  have rat : (M.map f).rank = Fintype.card (Fin (r+1)) :=
    (momentOnly_map_rank f paid rows cap).trans (Fintype.card_fin _).symm
  have fibres (I : Ideal AP) (maximal : I.IsMaximal) :
      (M.map (Ideal.Quotient.mk I)).rank = Fintype.card (Fin (r+1)) := by
    let _ := @Ideal.Quotient.field AP _ I maximal
    exact (momentOnly_map_rank (Ideal.Quotient.mk I) paid rows cap).trans (Fintype.card_fin _).symm
  have found := exists_oneSpare_integer_evaluations M f
    (by rw [Fintype.card_fin]; omega) (by omega) rat fibres
  dsimp only at found
  rw [show q+1-Fintype.card (Fin (r+1)) = q-r by rw [Fintype.card_fin]; omega] at found
  obtain ⟨x,L,inv⟩ := found
  refine ⟨x,L,?_⟩
  have same : evalStack M (fun i => (x i : AP)) = scalarBank paid q (r+1) (fun i => (x i : AP)) := by
    ext i j
    cases i <;> rfl
  exact same ▸ inv

/-- The same integer clocks and literal left inverse work over any
paid ring by base change. No rank or cardinality premise survives. -/
theorem exists_paid_oneSpare_integer_bank {p q r : ℕ}
    (paid : IsUnit (p.factorial : R)) (rows : r≤q) (cap : q+(r+1)≤p) :
    ∃ x : Fin (q-r+1) → ℤ,
      ∃ L : Matrix (Fin (q+1)) (Fin (r+1) ⊕ Fin (q-r+1)) R,
        L * scalarBank paid q (r+1) (fun i => (x i : R)) = 1 := by
  obtain ⟨x,L,inv⟩ := exists_factorialLocalization_oneSpare_bank (p:=p) rows cap
  let f := factorialLocalization_toPaid paid
  refine ⟨x,L.map f,?_⟩
  have same : f ∘ (fun i => (x i : FactorialLocalization p)) = (fun i => (x i : R)) :=
    funext (fun i => map_intCast f (x i))
  rw [← same, ← scalarBank_map_paid f (factorialLocalization_paid p) paid cap,
    ← Matrix.map_mul, inv]
  exact Matrix.map_one f f.map_zero f.map_one

/-- Given the actual paid old-order data and genuine physical samples
at the selected integer clocks, decode the same normalized rooted
columns. Only the scalar bank construction changed. -/
theorem exists_paid_oneSpare_integer_decoder_plan {ι : Type*} [Fintype ι] [DecidableEq ι] {p q r : ℕ}
    (paid : IsUnit (p.factorial : R)) (rows : r≤q) (cap : q+(r+1)≤p) :
    ∃ x : Fin (q-r+1) → ℤ,
      ∀ {A : Matrix ι ι R} {b : ι → R}, HasOrder p A b →
      ∀ sample : Fin (q-r+1) → ι,
        (fun i => clocks A (sample i)) = (fun i => (x i : R)) →
        (∀ i, PureAt A (sample i) (q+1)) →
        ∃ D : Matrix (Fin (q+1)) ι R, ∀ (t : FiniteRootedTree) (ht : (t.order : ℕ)≤q+1),
          D *ᵥ normalized A t = Pi.single ⟨(t.order : ℕ)-1, by have := t.order.pos; omega⟩ 1 := by
  obtain ⟨x,L,inv⟩ := exists_paid_oneSpare_integer_bank paid rows cap
  refine ⟨x, fun {A} {b} hold sample realize pure => ?_⟩
  refine ⟨L * actualBank (r+1) A b sample, fun t ht => ?_⟩
  rw [← Matrix.mulVec_mulVec, actualBank_column paid hold cap sample pure t ht, realize,
    ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]

end RKResearch.Certified.PaidRingMomentDecoder
