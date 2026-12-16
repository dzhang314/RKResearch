module

public import RKCert.ReviewedNative.PaidRingTwoBankDecoder
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.SetLike.Fintype
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A two-bank scalar decoder over the factorial localization -/

namespace RKResearch.Certified.PaidRingMomentDecoder

open FiniteRootedTree TwoDonorDense
open scoped Matrix

/-- Nonzero elements of a localization of a ring with finite quotients
have finite ideal support. Contract the ideals after clearing one
denominator of the given element. -/
theorem finite_ideals_containing_localized_nonzero {B R : Type*} [CommRing B] [CommRing R]
    [Ring.HasFiniteQuotients B] [Algebra B R] (M : Submonoid B) [IsLocalization M R]
    {x : R} (nonzero : x≠0) :
    Set.Finite {I : Ideal R | x ∈ I} := by
  obtain ⟨b,a,ha⟩ := IsLocalization.exists_integer_multiple' M x
  have num : a≠0 := by
    intro zero
    apply nonzero
    apply (IsLocalization.map_units R b).mul_right_cancel
    rw [zero_mul, ← ha, zero, map_zero]
  let J : Ideal B := Ideal.span {a}
  have _ : Finite (B ⧸ J) :=
    Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp num)
  have above : {I : Ideal B | Ideal.comap (Ideal.Quotient.mk J) ⊥ ≤ I}.Finite :=
    .of_equiv _ (Ideal.relIsoOfSurjective _ Ideal.Quotient.mk_surjective).toEquiv
  have finiteBase : {I : Ideal B | a ∈ I}.Finite := by
    simpa [J, ← RingHom.ker_eq_comap_bot] using above
  apply Set.Finite.of_injOn (f := fun I : Ideal R => I.under B) _ _ finiteBase
  · intro I mem
    change algebraMap B R a ∈ I
    rw [ha]
    exact I.mul_mem_right _ mem
  · intro I _ I' _ eq
    simpa only [IsLocalization.map_under M R] using congrArg (Ideal.map (algebraMap B R)) eq

private theorem finite_deficient_square_fibres {R K m n : Type*} [CommRing R] [Field K]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (A : Matrix m n R) (f : R →+* K)
    (rank : Function.Injective (A.map f).mulVec)
    (finiteSupport : ∀ x : R, x≠0 → Set.Finite {I : Ideal R | x ∈ I}) :
    Set.Finite {I : Ideal R | I.IsMaximal ∧
      ¬Function.Injective (A.map (Ideal.Quotient.mk I)).mulVec} := by
  let B := A.submatrix e id
  have squareRank : Function.Injective (B.map f).mulVec := by
    intro x y same
    apply rank
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun same j
  have unit := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp squareRank)
  have live : B.det≠0 := by
    intro dead
    apply unit.ne_zero
    change (f.mapMatrix B).det = 0
    rw [← RingHom.map_det, dead, map_zero]
  apply (finiteSupport B.det live).subset
  intro I hI
  by_contra outside
  have maximal := hI.1
  let _ := @Ideal.Quotient.field R _ I maximal
  let g := Ideal.Quotient.mk I
  have detLive : (B.map g).det ≠ 0 := by
    change (g.mapMatrix B).det ≠ 0
    rw [← RingHom.map_det]
    exact fun zero => outside (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have recover : Function.Injective (B.map g).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr detLive))
  exact hI.2 (fun x y same => recover (funext fun j => congrFun same (e j)))

/-- The universal coefficient ring in which p! is a unit. -/
abbrev FactorialLocalization (p : ℕ) := Localization (Submonoid.powers (p.factorial : ℤ))

theorem factorialLocalization_paid (p : ℕ) : IsUnit (p.factorial : FactorialLocalization p) := by
  simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit
    (S:=FactorialLocalization p) (p.factorial : ℤ)

/-- Map the factorial localization to any ring with the same paid
factorial. The clock family and the decoder may be transported by
this one map. -/
noncomputable def factorialLocalization_toPaid {R : Type*} [CommRing R] {p : ℕ}
    (paid : IsUnit (p.factorial : R)) : FactorialLocalization p →+* R :=
  IsLocalization.Away.lift (g:=Int.castRingHom R) (p.factorial : ℤ) <| by
    simpa only [map_natCast] using paid

/-- Construct both banks over ℤ[1/p!], with no finite-fibre or fixed
unit-minor premise. The first bank uses paid integer clocks with full
rank over ℚ; the second repairs its finitely many deficient fibres. -/
theorem exists_factorialLocalization_two_bank {p q r : ℕ}
    (rows : r≤q) (cap : q+(r+1)≤p) :
    ∃ clock : Fin (q-r) ⊕ Fin (q-r) → FactorialLocalization p,
      ∃ L : Matrix (Fin (q+1)) (Fin (r+1) ⊕ (Fin (q-r) ⊕ Fin (q-r))) (FactorialLocalization p),
        L * scalarBank (factorialLocalization_paid p) q (r+1) clock = 1 := by
  let R := FactorialLocalization p
  let paid := factorialLocalization_paid p
  have payQ : IsUnit (p.factorial : ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
  let f := factorialLocalization_toPaid payQ
  obtain ⟨pick, rank⟩ := exists_paid_grid_bank_completion payQ rows cap
  let first : Fin (q-r) → R := fun i => ((pick i).val : R)
  have rankQ : Function.Injective ((scalarBank paid q (r+1) first).map f).mulVec := by
    rw [scalarBank_map_field f paid cap,
      show f ∘ first = (fun i => ((pick i).val : ℚ)) from funext (fun i => map_natCast f _)]
    exact rank
  let e : Fin (q+1) ≃ Fin (r+1) ⊕ Fin (q-r) :=
    (finSumFinEquiv.trans (finCongr (by omega))).symm
  have finiteBad := finite_deficient_square_fibres e (scalarBank paid q (r+1) first) f rankQ
    (fun _ nz => finite_ideals_containing_localized_nonzero (Submonoid.powers (p.factorial : ℤ)) nz)
  obtain ⟨second, fibres⟩ := exists_residue_injective_two_bank paid rows cap first finiteBad
  exact ⟨Sum.elim first second, ResidueMatrixSplit.exists_leftInverse_of_residue_injective _ fibres⟩

/-- Transport the same universal bank and its literal left inverse
to any paid commutative ring. No domain, characteristic, field-size,
or finite-residue assumption is imposed on that ring. -/
theorem exists_paid_two_bank_leftInverse {R : Type*} [CommRing R] {p q r : ℕ}
    (paid : IsUnit (p.factorial : R)) (rows : r≤q) (cap : q+(r+1)≤p) :
    ∃ clock : Fin (q-r) ⊕ Fin (q-r) → R,
      ∃ L : Matrix (Fin (q+1)) (Fin (r+1) ⊕ (Fin (q-r) ⊕ Fin (q-r))) R,
        L * scalarBank paid q (r+1) clock = 1 := by
  obtain ⟨clock,L,inv⟩ := exists_factorialLocalization_two_bank (p:=p) rows cap
  let f := factorialLocalization_toPaid paid
  refine ⟨f ∘ clock, L.map f, ?_⟩
  rw [← scalarBank_map_paid f (factorialLocalization_paid p) paid cap,
    ← Matrix.map_mul, inv]
  exact Matrix.map_one f f.map_zero f.map_one

/-- Once the two banks' chosen clocks are realized on sufficiently
pure physical stages of an actual order-p tableau, the existing
rooted-column decoder applies, without any rank or unit-minor premise. -/
theorem exists_paid_two_bank_decoder_plan {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {p q r : ℕ}
    (paid : IsUnit (p.factorial : R)) (rows : r≤q) (cap : q+(r+1)≤p) :
    ∃ clock : Fin (q-r) ⊕ Fin (q-r) → R,
      ∀ {A : Matrix ι ι R} {b : ι → R}, HasOrder p A b →
      ∀ sample : Fin (q-r) ⊕ Fin (q-r) → ι,
        (fun i => clocks A (sample i)) = clock →
        (∀ i, PureAt A (sample i) (q+1)) →
      ∃ D : Matrix (Fin (q+1)) ι R, ∀ (t : FiniteRootedTree) (ht : (t.order : ℕ)≤q+1),
        D *ᵥ normalized A t = Pi.single ⟨(t.order : ℕ)-1,by have := t.order.pos; omega⟩ 1 := by
  obtain ⟨clock,L,inv⟩ := exists_paid_two_bank_leftInverse paid rows cap
  refine ⟨clock, fun hold sample realize pure => ?_⟩
  apply exists_decoder_of_residue_bank paid hold cap sample pure
  intro I _
  let f := Ideal.Quotient.mk I
  have inv' : L.map f * (scalarBank paid q (r+1) clock).map f = 1 := by
    rw [← Matrix.map_mul, inv]
    exact Matrix.map_one f f.map_zero f.map_one
  rw [realize]
  intro x y same
  have mapped := congrArg (fun v => L.map f *ᵥ v) same
  change L.map f *ᵥ ((scalarBank paid q (r+1) clock).map f *ᵥ x) =
    L.map f *ᵥ ((scalarBank paid q (r+1) clock).map f *ᵥ y) at mapped
  simpa only [Matrix.mulVec_mulVec, inv', Matrix.one_mulVec] using mapped

end RKResearch.Certified.PaidRingMomentDecoder
