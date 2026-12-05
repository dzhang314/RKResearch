module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSqrt2Eliminant
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Evaluate the two formal archive equations at the original
tableau's ratios. The polynomial quotient commutes with this
evaluation without a cancellation; its identification with the
physical row is the original guarded ingress. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section
open Polynomial
open SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource CubicReads DelayedRatio
open ArchiveQ0.ExteriorPencil.ConstantColumns

variable {K : Type*} [Field K] [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The unchanged original hypotheses pay the scalar guard and
both zeros after evaluating the symbolic variable V. -/
theorem actual_archive_symbolic_section_zeros (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) (φ : Base→+*K) (opening : φ firstOpening=F.t/g) :
    ratioGuard g (F.t/g) (F.u/g)≠0 ∧
      (symbolicS.map (eval₂RingHom φ g)).eval (F.u/g)=0 ∧
      (symbolicI3.map (eval₂RingHom φ g)).eval (F.u/g)=0 := by
  let e : Base[X]→+*K := eval₂RingHom φ g
  let f : (Base[X])[X]→+*K := eval₂RingHom e (F.u/g)
  let g₀ : (Base[X])[X] := C (X:Base[X])
  let u₀ : (Base[X])[X] := C (C firstOpening)
  let v₀ : (Base[X])[X] := X
  let q₀ := archiveSectionCofactors g₀ u₀ v₀
  have hg : f g₀=g := by simp [f,e,g₀]
  have hu : f u₀=F.t/g := by simp [f,e,u₀,opening]
  have hv : f v₀=F.u/g := by simp [f,v₀]
  obtain ⟨hguard,hs,hi⟩ :=
    actual_archive_section_zeros F o lo ng hd clean sourceOnly opposite f u₀ v₀ hu hv
  have hq (i : Fin 4) : f (q₀ i)=(polynomialQuotient u₀ v₀ i).eval₂ f g := by
    change f ((polynomialQuotient u₀ v₀ i).eval g₀)=
      (polynomialQuotient u₀ v₀ i).eval₂ f g
    simpa only [hg] using
      (eval₂_at_apply (p:=polynomialQuotient u₀ v₀ i) f g₀).symm
  refine ⟨?_,?_,?_⟩
  · simpa only [hu,hv] using hguard
  · rw [eval_map]
    change f (tensorValue g₀ (u₀+v₀) (u₀*v₀) SymmetricSource.coefficients)=0
    rw [FrontClock.map_tensor,map_add,map_mul,hg]
    exact hs
  · rw [eval_map]
    change f (archivePrimitiveI3 g₀ u₀ v₀ q₀)=0
    rw [archivePrimitiveI3_map,hg,funext hq]
    exact hi

/-- The two original zeros kill the same padded resultant,
regardless of degree drops under this physical specialization. -/
theorem actual_archive_diagonal_eliminant_eval_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) (φ : Base→+*K) (opening : φ firstOpening=F.t/g) :
    diagonalEliminant.eval₂ φ g=0 := by
  let e : Base[X]→+*K := eval₂RingHom φ g
  obtain ⟨_,hs,hi⟩ :=
    actual_archive_symbolic_section_zeros F o lo ng hd clean sourceOnly opposite φ opening
  have sdeg : (symbolicS.map e).natDegree≤18 := by
    calc
      _≤symbolicS.natDegree := natDegree_map_le
      _=18 := symbolic_S_degree
  have ideg : (symbolicI3.map e).natDegree≤symbolicI3.natDegree := natDegree_map_le
  have sz : (18:ℕ)≠0 ∨ symbolicI3.natDegree≠0 := Or.inl (by decide)
  have h := PaddedProjection.common_root sdeg ideg sz hs hi
  rw [resultant_map_map] at h
  simpa only [diagonalEliminant,e,coe_eval₂RingHom] using h

private theorem integer_two_nonsquare (n : ℤ) : (2:ℤ)≠n*n := by
  intro h
  have no : ∀ a : ZMod 4, (2:ZMod 4)≠a*a := by decide
  let f : ℤ→+*ZMod 4 := Int.castRingHom _
  apply no (f n)
  simpa only [map_ofNat,map_mul] using congrArg f h

private def physical_sqrt2 (u : K) (clean : beta u=0) :
    {r : K // r*r=(2:ℤ)} :=
  ⟨u-1,by
    have h : (u-1)*(u-1)=(2:K)-beta u := by unfold beta; ring
    simpa only [clean,sub_zero,Int.cast_ofNat] using h⟩

/-- The original diagonal is a root of the fixed nonzero eliminant
under the injective embedding selected by its actual first opening. -/
theorem actual_archive_nonzero_eliminant_root (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) :
    ∃ φ : Base→+*K, Function.Injective φ ∧ φ firstOpening=F.t/g ∧
      diagonalEliminant.map φ≠0 ∧ (diagonalEliminant.map φ).eval g=0 := by
  let r := physical_sqrt2 (F.t/g) clean
  let φ : Base→+*K := Zsqrtd.lift r
  have inj : Function.Injective φ := Zsqrtd.lift_injective r integer_two_nonsquare
  have radical : φ (Zsqrtd.sqrtd : Base)=F.t/g-1 := by
    simp only [φ,Zsqrtd.lift_apply_apply,Zsqrtd.re_sqrtd,Zsqrtd.im_sqrtd,
      Int.cast_zero,Int.cast_one,zero_add,one_mul,r,physical_sqrt2]
  have opening : φ firstOpening=F.t/g := by
    rw [firstOpening,map_add,map_one,radical]
    ring
  refine ⟨φ,inj,opening,(Polynomial.map_ne_zero_iff inj).2 symbolic_diagonal_eliminant_ne_zero,?_⟩
  rw [eval_map]
  exact actual_archive_diagonal_eliminant_eval_zero F o lo ng hd clean sourceOnly opposite φ opening

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section
