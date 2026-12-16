module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

/-! # Left inverses detected on maximal residues

A rectangular matrix need not have any globally unit square minor.
We use the ideal of scalars admitting a scaled left inverse.
-/

namespace RKResearch.Certified.ResidueMatrixSplit

open scoped Matrix

variable {R rows cols : Type*} [CommRing R] [Fintype rows] [Fintype cols] [DecidableEq cols]

/-- Scalars already payable as a matrix multiple of the same
identity. This packages arbitrary determinant combinations without
requiring a choice of square minors. -/
private def leftScaleIdeal (M : Matrix rows cols R) : Ideal R where
  carrier := {a | ∃ L : Matrix cols rows R, L*M=a • (1 : Matrix cols cols R)}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨A+B,by rw [Matrix.add_mul,hA,hB,add_smul]⟩
  smul_mem' := by
    rintro a b ⟨B,hB⟩
    exact ⟨a • B,by rw [Matrix.smul_mul,hB,smul_smul]; rfl⟩

/-- A left inverse over every maximal quotient gives one literal
matrix left inverse over the original ring. Lift each residue
inverse, then use the adjugate of its square composite. -/
theorem exists_leftInverse_of_residue_splits (M : Matrix rows cols R)
    (split : ∀ I : Ideal R, I.IsMaximal →
      ∃ L : Matrix cols rows (R ⧸ I), L*M.map (Ideal.Quotient.mk I)=1) :
    ∃ L : Matrix cols rows R, L*M=1 := by
  classical
  let J := leftScaleIdeal M
  have top : J=⊤ := by
    by_contra common
    obtain ⟨I,hI,sub⟩ := Ideal.exists_le_maximal J common
    obtain ⟨B,hB⟩ := split I hI
    choose c hC using fun i j => Ideal.Quotient.mk_surjective (B i j)
    let C : Matrix cols rows R := c
    have lift : C.map (Ideal.Quotient.mk I)=B := Matrix.ext hC
    have reduces : (C*M).map (Ideal.Quotient.mk I)=1 := by rw [Matrix.map_mul,lift,hB]
    have supported : (C*M).det∈J :=
      ⟨(C*M).adjugate*C,by rw [Matrix.mul_assoc,Matrix.adjugate_mul]⟩
    have zero := Ideal.Quotient.eq_zero_iff_mem.mpr (sub supported)
    rw [RingHom.map_det] at zero
    change ((C*M).map (Ideal.Quotient.mk I)).det=0 at zero
    rw [reduces,Matrix.det_one] at zero
    exact Ideal.Quotient.zero_ne_one_iff.mpr hI.ne_top zero.symm
  have paid : (1 : R)∈J := by rw [top]; trivial
  obtain ⟨L,hL⟩ := paid
  exact ⟨L,by simpa using hL⟩

/-- It suffices that the observed coefficient vector is uniquely
determined in every residue field. In particular no fixed unit
minor or global injectivity premise is needed. -/
theorem exists_leftInverse_of_residue_injective (M : Matrix rows cols R)
    (injective : ∀ I : Ideal R, I.IsMaximal →
      Function.Injective ((M.map (Ideal.Quotient.mk I)).mulVec)) :
    ∃ L : Matrix cols rows R, L*M=1 := by
  classical
  apply exists_leftInverse_of_residue_splits M
  intro I hI
  let _ := @Ideal.Quotient.field R _ I hI
  let m := M.map (Ideal.Quotient.mk I)
  have ker : LinearMap.ker m.mulVecLin=⊥ :=
    LinearMap.ker_eq_bot.mpr (injective I hI)
  obtain ⟨G,hG⟩ := m.mulVecLin.exists_leftInverse_of_injective ker
  refine ⟨G.toMatrix',Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  exact hG

end RKResearch.Certified.ResidueMatrixSplit
