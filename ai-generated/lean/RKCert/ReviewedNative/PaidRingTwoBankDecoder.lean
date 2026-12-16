module

public import RKCert.ReviewedNative.PaidRingMomentDecoder
import RKCert.ReviewedNative.MatrixRowCompletion
import RKCert.ReviewedNative.PaidHullMoments
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Paid finite-fibre rank and a CRT choice of a second observation bank -/

namespace RKResearch.Certified.PaidRingMomentDecoder

open FiniteRootedTree TwoDonorDense SDIRKInterpolationLayer ParametricNodalMoments
open scoped Matrix

/-- In a paid field, the first r+1 moment rows can be completed by
exactly q-r evaluations chosen from the integer grid 0,...,q. -/
theorem exists_paid_grid_bank_completion {K : Type*} [Field K] {p q r : ℕ}
    (paid : IsUnit (p.factorial : K)) (rows : r≤q) (cap : q+(r+1)≤p) :
    ∃ pick : Fin (q-r) → Fin (q+1),
      Function.Injective
        (MixedMomentSampleDecoder.scalarBank q (r+1) (fun i => ((pick i).val : K))).mulVec := by
  let M : Matrix (Fin (r+1)) (Fin (q+1)) K :=
    Matrix.of (fun i j => 1 / ((i.val+j.val+1 : ℕ) : K))
  let take : Fin (r+1) → Fin (q+1) := Fin.castLE (by omega)
  let H := M.submatrix id take
  have Hentry (i j : Fin (r+1)) : H i j = 1 / ((i.val+j.val+1 : ℕ) : K) := rfl
  have Hi : Function.Injective H.mulVec := (injective_iff_map_eq_zero H.mulVecLin).mpr <| by
    intro v dead
    apply paid_shiftedHilbert_kernel (r:=r) (m:=p) 1 (by decide) (by omega)
      (fun _ pos bound => natCast_ne_zero_of_paid_factorial paid.ne_zero pos bound)
    intro i
    have h : (∑ j : Fin (r+1), H i j * v j) = 0 := congrFun dead i
    simpa only [Hentry, one_div, div_eq_mul_inv, one_mul, mul_comm] using h
  have Hl : Function.Injective H.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp Hi)
  have Ml : LinearIndependent K M.row := Matrix.vecMul_injective_iff.mp <| by
    intro x y same
    apply Hl
    funext j
    exact congrFun same (take j)
  let clock : Fin (q+1) → K := fun j => (j.val : K)
  let V := Matrix.vandermonde clock
  have Vu : IsUnit V :=
    (Matrix.isUnit_iff_isUnit_det V).mpr (unit_vandermonde clock (grid_separated paid (by omega)))
  have Vrange : LinearMap.range V.vecMulLinear = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.vecMul_surjective_iff_isUnit.mpr Vu)
  rw [range_vecMulLinear] at Vrange
  have found := MatrixRowCompletion.exists_mulVec_injective_completion M V.row Ml Vrange
  rw [show q+1-(r+1)=q-r by omega] at found
  obtain ⟨pick, rank⟩ := found
  refine ⟨pick, ?_⟩
  have swap :
      Matrix.of (Sum.elim M (V.row ∘ pick)) =
        MixedMomentSampleDecoder.scalarBank q (r+1) (fun i => ((pick i).val : K)) := by
    ext j k
    cases j <;> rfl
  exact swap ▸ rank

variable {R : Type*} [CommRing R]

/-- Paid scalar rows commute with ring maps, with no separate choice
of inverses needed in the image ring. -/
theorem scalarBank_map_paid {S σ : Type*} [CommRing S] (f : R →+* S) {p q r : ℕ}
    (paid : IsUnit (p.factorial : R)) (paid' : IsUnit (p.factorial : S))
    (range : q+r≤p) (x : σ → R) :
    (scalarBank paid q r x).map f = scalarBank paid' q r (f ∘ x) := by
  ext j k
  cases j with
  | inl j =>
    let n := j.val+k.val+1
    have pos : 0<n := by dsimp [n]; omega
    have cap : n≤p := by
      have hj := j.isLt
      have hk := k.isLt
      dsimp [n]
      omega
    change f (factorialReciprocal paid n) = factorialReciprocal paid' n
    apply (isUnit_nat_of_factorial paid' pos cap).mul_left_cancel
    rw [mul_factorialReciprocal paid' pos cap]
    simpa only [map_mul, map_natCast, map_one] using
      congrArg f (mul_factorialReciprocal paid pos cap)
  | inr j => exact map_pow f _ _

private theorem scalarBank_map_injective_of_subfamily {S σ τ : Type*} [CommRing S]
    (f : R →+* S) {p q r : ℕ} (paid : IsUnit (p.factorial : R))
    (clock : τ → R) (keep : σ → τ)
    (rank : Function.Injective ((scalarBank paid q r (clock ∘ keep)).map f).mulVec) :
    Function.Injective ((scalarBank paid q r clock).map f).mulVec := by
  intro x y same
  apply rank
  funext i
  cases i with
  | inl i => exact congrFun same (Sum.inl i)
  | inr i => exact congrFun same (Sum.inr (keep i))

/-- For an existing first bank with finitely many deficient maximal
fibres, choose a second bank by CRT. No two clocks are required to
be different globally: each fibre uses its own completed row set. -/
theorem exists_residue_injective_two_bank {p q r : ℕ}
    (paid : IsUnit (p.factorial : R)) (rows : r≤q) (cap : q+(r+1)≤p)
    (first : Fin (q-r) → R)
    (finiteBad : Set.Finite {I : Ideal R | I.IsMaximal ∧ ¬Function.Injective
      ((scalarBank paid q (r+1) first).map (Ideal.Quotient.mk I)).mulVec}) :
    ∃ second : Fin (q-r) → R, ∀ I : Ideal R, I.IsMaximal →
      Function.Injective
        ((scalarBank paid q (r+1) (Sum.elim first second)).map (Ideal.Quotient.mk I)).mulVec := by
  classical
  let bad : Set (Ideal R) := {I | I.IsMaximal ∧ ¬Function.Injective
    ((scalarBank paid q (r+1) first).map (Ideal.Quotient.mk I)).mulVec}
  let _ : Fintype bad := finiteBad.fintype
  have complete : ∀ I : bad, ∃ clock : Fin (q-r) → R,
      Function.Injective
        ((scalarBank paid q (r+1) clock).map (Ideal.Quotient.mk I.val)).mulVec := by
    intro I
    let _ := @Ideal.Quotient.field R _ I.val I.property.1
    let f := Ideal.Quotient.mk I.val
    have paid' : IsUnit (p.factorial : R ⧸ I.val) := by
      simpa only [map_natCast] using paid.map f
    obtain ⟨pick, rank⟩ := exists_paid_grid_bank_completion paid' rows cap
    refine ⟨fun i => ((pick i).val : R), ?_⟩
    rw [scalarBank_map_field f paid cap,
      show f ∘ (fun i => ((pick i).val : R)) = (fun i => ((pick i).val : R ⧸ I.val)) from
        funext (fun i => map_natCast f (pick i).val)]
    exact rank
  choose localClock localRank using complete
  have comaximal : Pairwise (fun I J : bad => IsCoprime I.val J.val) := by
    intro I J ne
    let _ : I.val.IsMaximal := I.property.1
    let _ : J.val.IsMaximal := J.property.1
    exact Ideal.isCoprime_of_isMaximal (fun eq => ne (Subtype.ext eq))
  have lift : ∀ i : Fin (q-r), ∃ c : R, ∀ I : bad,
      Ideal.Quotient.mk I.val c = Ideal.Quotient.mk I.val (localClock I i) := by
    intro i
    exact Ideal.pi_quotient_surjective comaximal (fun I => Ideal.Quotient.mk I.val (localClock I i))
  choose second hsecond using lift
  refine ⟨second, fun I hI => ?_⟩
  by_cases good : Function.Injective ((scalarBank paid q (r+1) first).map (Ideal.Quotient.mk I)).mulVec
  · exact scalarBank_map_injective_of_subfamily _ paid (Sum.elim first second) Sum.inl good
  · let J : bad := ⟨I, hI, good⟩
    let f := Ideal.Quotient.mk I
    have same : (scalarBank paid q (r+1) second).map f =
        (scalarBank paid q (r+1) (localClock J)).map f := by
      ext j k
      cases j with
      | inl j => rfl
      | inr j =>
        change f (second j ^ k.val) = f (localClock J j ^ k.val)
        rw [map_pow, map_pow, show f (second j) = f (localClock J j) from hsecond j J]
    have recover : Function.Injective ((scalarBank paid q (r+1) second).map f).mulVec := by
      rw [same]
      exact localRank J
    exact scalarBank_map_injective_of_subfamily _ paid (Sum.elim first second) Sum.inr recover

end RKResearch.Certified.PaidRingMomentDecoder
