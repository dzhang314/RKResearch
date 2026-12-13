module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockRadicalOps
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSparseTime

@[expose] public section

/-! A paid six-slot state is used coefficientwise. The arithmetic
in a new row or outer Horner step touches only four ordinary
integer coordinates per time slot, with no nested model evaluation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (ZP)

abbrev QuadraticDoubleTimeTape := Fin 6 → QuadraticDoubleZ4

def QuadraticDoubleTapeFit (p : QuadraticDoubleTimeModel) (q : QuadraticDoubleTimeTape) : Prop :=
  ∀ j : Fin 6, MonicCoefficientModel.coeff p j=quadraticDoubleModelPack (q j)

structure QuadraticDoubleTimeWeights where
  c0 : QuadraticDoubleZ4
  c1 : QuadraticDoubleZ4
  c2 : QuadraticDoubleZ4

noncomputable def quadraticDoubleSparseWeights (w : QuadraticDoubleTimeWeights) : QuadraticDoubleTimeModel :=
  quadraticDoubleSparseTime 5 (quadraticDoubleModelPack w.c0)
    (quadraticDoubleModelPack w.c1) (quadraticDoubleModelPack w.c2)

def quadraticDoubleTapeAtom (p : ZP) : QuadraticDoubleTimeTape :=
  fun j => QuadraticDoubleZ4.ofInt (p.getD j.val 0)

def quadraticDoubleTapeAdd (p q : QuadraticDoubleTimeTape) : QuadraticDoubleTimeTape :=
  fun j => (p j).add (q j)

def quadraticDoubleTapeScale (k : ℤ) (p : QuadraticDoubleTimeTape) : QuadraticDoubleTimeTape :=
  fun j => (p j).scale k

def quadraticDoubleTapeSparseMul (w : QuadraticDoubleTimeWeights) (p : QuadraticDoubleTimeTape) :
    QuadraticDoubleTimeTape := fun j =>
  ((w.c0.mul (p j)).add
    (if 1≤j.val then w.c1.mul (p ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩)
      else QuadraticDoubleZ4.ofInt 0)).add
    (if 2≤j.val then w.c2.mul (p ⟨j.val-2,(Nat.sub_le _ _).trans_lt j.isLt⟩)
      else QuadraticDoubleZ4.ofInt 0)

def quadraticDoubleTapeSparseAtom (w : QuadraticDoubleTimeWeights) (p : ZP) :
    QuadraticDoubleTimeTape := fun j =>
  ((w.c0.scale (p.getD j.val 0)).add
    (if 1≤j.val then w.c1.scale (p.getD (j.val-1) 0) else QuadraticDoubleZ4.ofInt 0)).add
    (if 2≤j.val then w.c2.scale (p.getD (j.val-2) 0) else QuadraticDoubleZ4.ofInt 0)

noncomputable def quadraticDoubleTapeModel (q : QuadraticDoubleTimeTape) : QuadraticDoubleTimeModel :=
  MonicCoefficientModel.ofCoeffs (fun j => quadraticDoubleModelPack (q j))

theorem quadratic_double_tape_fit_model (q : QuadraticDoubleTimeTape) :
    QuadraticDoubleTapeFit (quadraticDoubleTapeModel q) q := by
  intro j
  exact MonicCoefficientModel.coeff_ofCoeffs _ j

theorem quadratic_double_tape_fit_replace {p : QuadraticDoubleTimeModel} {q : QuadraticDoubleTimeTape}
    (h : QuadraticDoubleTapeFit p q) : p=quadraticDoubleTapeModel q := by
  apply MonicCoefficientModel.Model.eq_fields
  intro j
  exact (h j).trans (quadratic_double_tape_fit_model q j).symm

theorem quadratic_double_tape_fit_unpack {p : QuadraticDoubleTimeModel} {q : QuadraticDoubleTimeTape}
    (h : QuadraticDoubleTapeFit p q) (j : Fin 6) :
    quadraticDoubleModelUnpack (MonicCoefficientModel.coeff p j)=q j := by
  rw [h j,quadratic_double_model_unpack_pack]

theorem quadratic_double_tape_fit_atom (p : ZP) :
    QuadraticDoubleTapeFit (IntegerPolyRootReplay.eval (p.take 6) quadraticDoubleLiteralTime)
      (quadraticDoubleTapeAtom p) := by
  intro j
  rw [quadraticDoubleLiteralTime,quadratic_double_time_atom_prefix_coeff 5 p j,
    quadraticDoubleTapeAtom,quadratic_double_pack_int]

theorem quadratic_double_tape_fit_add {p q : QuadraticDoubleTimeModel} {P Q : QuadraticDoubleTimeTape}
    (hp : QuadraticDoubleTapeFit p P) (hq : QuadraticDoubleTapeFit q Q) :
    QuadraticDoubleTapeFit (p+q) (quadraticDoubleTapeAdd P Q) := by
  intro j
  rw [quadratic_double_model_coeff_add,hp j,hq j,quadraticDoubleTapeAdd,quadratic_double_pack_add]

theorem quadratic_double_tape_fit_scale (k : ℤ) {p : QuadraticDoubleTimeModel} {P : QuadraticDoubleTimeTape}
    (hp : QuadraticDoubleTapeFit p P) :
    QuadraticDoubleTapeFit ((k:QuadraticDoubleTimeModel)*p) (quadraticDoubleTapeScale k P) := by
  intro j
  rw [quadratic_double_model_coeff_int_mul,hp j,quadraticDoubleTapeScale,quadratic_double_pack_scale]

theorem quadratic_double_tape_fit_sparse_mul (w : QuadraticDoubleTimeWeights)
    {p : QuadraticDoubleTimeModel} {P : QuadraticDoubleTimeTape} (hp : QuadraticDoubleTapeFit p P) :
    QuadraticDoubleTapeFit (quadraticDoubleSparseWeights w*p) (quadraticDoubleTapeSparseMul w P) := by
  intro j
  rw [quadraticDoubleSparseWeights,quadratic_double_sparse_time_mul_coeff,hp j,
    hp ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩,hp ⟨j.val-2,(Nat.sub_le _ _).trans_lt j.isLt⟩]
  by_cases h₁ : 1≤j.val <;> by_cases h₂ : 2≤j.val <;>
    simp only [quadraticDoubleTapeSparseMul,h₁,h₂,ite_true,ite_false,quadratic_double_pack_add,
      quadratic_double_pack_mul,quadratic_double_pack_int,Int.cast_zero]

theorem quadratic_double_tape_sparse_atom (w : QuadraticDoubleTimeWeights) (p : ZP) :
    quadraticDoubleTapeSparseMul w (quadraticDoubleTapeAtom p)=quadraticDoubleTapeSparseAtom w p := by
  funext j
  simp only [quadraticDoubleTapeSparseMul,quadraticDoubleTapeSparseAtom,quadraticDoubleTapeAtom,
    quadratic_double_z4_mul_integer]

theorem quadratic_double_tape_fit_sparse_atom (w : QuadraticDoubleTimeWeights) (p : ZP) :
    QuadraticDoubleTapeFit (quadraticDoubleSparseWeights w*
      IntegerPolyRootReplay.eval (p.take 6) quadraticDoubleLiteralTime)
      (quadraticDoubleTapeSparseAtom w p) := by
  rw [←quadratic_double_tape_sparse_atom]
  exact quadratic_double_tape_fit_sparse_mul w (quadratic_double_tape_fit_atom p)

/-- One literal inner or outer Horner edge, using any paid
coefficient tape for the tail. -/
theorem quadratic_double_tape_horner_step (w : QuadraticDoubleTimeWeights)
    {a q : QuadraticDoubleTimeModel} {A Q : QuadraticDoubleTimeTape}
    (ha : QuadraticDoubleTapeFit a A) (hq : QuadraticDoubleTapeFit q Q) :
    QuadraticDoubleTapeFit (a+quadraticDoubleSparseWeights w*q)
      (quadraticDoubleTapeAdd A (quadraticDoubleTapeSparseMul w Q)) :=
  quadratic_double_tape_fit_add ha (quadratic_double_tape_fit_sparse_mul w hq)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
