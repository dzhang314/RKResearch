module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveTensorIngress
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawGuardTransfer
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveEvaluation
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The incidence omitting row 3 uses only the ordinary forward
rows and the polynomial primitive cofactors. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource CubicReads DelayedRatio
open ArchiveQ0.ExteriorPencil.ConstantColumns Polynomial

variable {R : Type*} [CommRing R]

/-- Ring-level incidence for the three ordinary forward rows.
The dummy fifth pair is never read. -/
def archivePrimitiveI3 (g u v : R) (q : Fin 4→R) : R :=
  incidenceDet (fun i=>archiveParameterRow g v (archiveCleanForwardNumerator u) (2+4*u)
    (archiveCofactorDeck g u v q) ⟨0,0⟩ i.castSucc)

private theorem archive_before_fifth (g v : R) (a : Fin 3→R) (ε : R)
    (pairs : Fin 6→Pair R) (r s : Pair R) (i : Fin 3) :
    archiveParameterRow g v a ε pairs r i.castSucc=
      archiveParameterRow g v a ε pairs s i.castSucc := by
  have no : i.castSucc≠(3:Fin 4) := Fin.castSucc_ne_last i
  simp only [archiveParameterRow,ite_eq_right no]

variable {K : Type*} [Field K] [CharZero K]

/-- Doubling the clean forward input multiplies each of the
three selected rows by two, so the omitted-row incidence
has the exact relation used by the finite section. -/
theorem archive_primitive_I3_scale (g u v : K) (clean : beta u=0) :
    archivePrimitiveI3 g u v (archivePrimitiveCofactors g u v)=
      (8:K)*archiveParameterMinor g u v Fin.castSucc := by
  obtain ⟨coef,eps⟩:=archive_clean_forward_polynomial u clean
  let q:=archivePrimitiveCofactors g u v
  let pairs:=archiveClockDeck g u v
  let a:=forwardCoefficients u
  let ε:=archiveForwardEpsilon a
  have same : archiveCofactorDeck g u v q=pairs := rfl
  have rows (i : Fin 3) :
      archiveParameterRow g v (archiveCleanForwardNumerator u) (2+4*u)
        (archiveCofactorDeck g u v q) ⟨0,0⟩ i.castSucc=
      fun j=>2*pureArchiveRow g u v i.castSucc j := by
    rw [←coef,←eps,same,archive_parameter_forward_scale]
    change (fun j=>2*archiveParameterRow g v a ε pairs ⟨0,0⟩ i.castSucc j)=
      (fun j=>2*archiveParameterRow g v a ε pairs (archiveFifthPair g u v) i.castSucc j)
    rw [archive_before_fifth g v a ε pairs ⟨0,0⟩ (archiveFifthPair g u v) i]
  calc
    _=incidenceDet (fun i j=>2*pureArchiveRow g u v i.castSucc j) :=
      congrArg incidenceDet (funext rows)
    _=_ := by
      rw [incidenceDet_row_scale (fun _=>(2:K)) (fun i=>pureArchiveRow g u v i.castSucc)]
      norm_num [archiveParameterMinor]

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The original clean-source chart supplies common zeros of
the tensor and the polynomial-quotient I3 over the stated
coefficient map. No projection or valuation is used. -/
theorem actual_archive_section_zeros (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) (f : R→+*K) (u v : R)
    (hu : f u=F.t/g) (hv : f v=F.u/g) :
    ratioGuard g (f u) (f v)≠0 ∧
      tensorValue g (f u+f v) (f u*f v) SymmetricSource.coefficients=0 ∧
      archivePrimitiveI3 g (f u) (f v) (fun i=>eval₂ f g (polynomialQuotient u v i))=0 := by
  obtain ⟨guard,zeros⟩:=actual_archive_parameter_minors F o lo ng hd clean sourceOnly opposite
  have h : ratioGuard g (f u) (f v)≠0 := by rwa [hu,hv]
  have tq : tensorValue g (f u+f v) (f u*f v) SymmetricSource.coefficients=0 := by
    rw [hu,hv]
    exact actual_archive_tensor_zero F o lo ng hd guard
  have qeq : archivePrimitiveCofactors g (f u) (f v)=
      fun i=>eval₂ f g (polynomialQuotient u v i) :=
    funext (archive_primitive_eq_eval f g u v h)
  refine ⟨h,tq,?_⟩
  rw [←qeq,hu,hv,archive_primitive_I3_scale _ _ _ clean,zeros Fin.castSucc,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
