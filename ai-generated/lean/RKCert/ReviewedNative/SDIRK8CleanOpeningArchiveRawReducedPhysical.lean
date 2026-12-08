module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveDividedPhysical
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorMiddleScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! A completely polynomial raw-R deck for the valuation argument.
It uses the normalized exterior cofactor vector before the two
diagonal coefficient shifts. All original physical fits and the
fifth pair survive the common g² rescale. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock ShiftedWords CubicReads DelayedRatio
open ArchiveQ0
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

section Ring
variable {R : Type*} [CommRing R]

def archiveRawNormalizedR (g u v : R) : Fin 4→R :=
  cofactors (normalized g u v)

def archiveRawReducedDeck (g u v : R) : Fin 6→Pair R :=
  reducedClockDeck g u v (archiveRawNormalizedR g u v)

def archiveRawReducedRho (g u v : R) : Pair R :=
  reducedFifthPair g u v (archiveRawNormalizedR g u v)

def archiveRawDividedRow (g u v : R) (i : Fin 4) : Fin 3→R :=
  archiveDividedRow g v (archiveCleanForwardNumerator u) (2+4*u)
    (archiveRawReducedDeck g u v) (archiveRawReducedRho g u v) i

/-- The literal raw cofactor differs from the undone normalized
exterior vector by just the two visible guards and g².
No polynomial division or nonzero element is used. -/
theorem archive_raw_reduced_factor (g u v : R) :
    archivedRawClockCofactors g u v=
      fun i=>(g^2*rearGuard u*rearGuard v)*
        reducedCofactors g u v (archiveRawNormalizedR g u v) i := by
  have h : archivedRawClockCofactors g u v=cofactors (archiveColumns g u v) := by
    funext i
    fin_cases i <;> rfl
  rw [h,cofactors_shift (cut g u) (cut g v) (archiveColumns g u v),
    archive_normalized_columns g u v (archive_rear_slots g u v),cofactors_guard_columns]
  funext i
  fin_cases i <;> simp [archiveRawNormalizedR,reducedCofactors,undo,guardCofactors,
    residualCofactors] <;> ring

end Ring

variable {K : Type*} [Field K]

private theorem ratioGuard_factor (g u v : K) :
    ratioGuard g u v=g^4*rearGuard u*rearGuard v := by
  unfold ratioGuard rearGuard
  ring

theorem archive_raw_reduced_primitive (g u v : K) (guard : ratioGuard g u v≠0) :
    reducedCofactors g u v (archiveRawNormalizedR g u v)=
      fun i=>g^2*archivePrimitiveCofactors g u v i := by
  funext i
  have h:=congrFun (archive_raw_reduced_factor g u v) i
  symm
  change g^2*((ratioGuard g u v)⁻¹*archivedRawClockCofactors g u v i)=_
  calc
    _=(ratioGuard g u v)⁻¹*(g^2*archivedRawClockCofactors g u v i):=by ring
    _=(ratioGuard g u v)⁻¹*((ratioGuard g u v)*
        reducedCofactors g u v (archiveRawNormalizedR g u v) i):=by
      rw [h,ratioGuard_factor]
      ring
    _=_:=by rw [←mul_assoc,inv_mul_cancel₀ guard,one_mul]

variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

theorem actual_raw_reduced_deck_fits (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (guard : ratioGuard g (F.t/g) (F.u/g)≠0) :
    let p:=archiveRawReducedDeck g (F.t/g) (F.u/g)
    ∀j,(p j).x=(p j).z*nodes A (stageDeck F 6 (by decide) j) := by
  let u:=F.t/g
  let v:=F.u/g
  let p:=archiveRawReducedDeck g u v
  let q:=archiveClockDeck g u v
  let r:=archiveRawNormalizedR g u v
  have du : rearGuard u≠0 := by
    intro e
    apply guard
    change ratioGuard g u v=0
    rw [ratioGuard_factor,e,mul_zero,zero_mul]
  have dv : rearGuard v≠0 := by
    intro e
    apply guard
    change ratioGuard g u v=0
    rw [ratioGuard_factor,e,mul_zero]
  have live (j : Fin 6) : reducedClockScale g u v j≠0 := by
    fin_cases j
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
    · exact mul_ne_zero ng dv
    · exact mul_ne_zero ng du
    · exact one_ne_zero
  have scale : archiveCofactorDeck g u v (reducedCofactors g u v r)=
      archiveRescaleDeck (g^2) q := by
    rw [archive_raw_reduced_primitive g u v guard,archive_cofactor_deck_scale]
    rfl
  have same : (fun j=>archiveScalePair (reducedClockScale g u v j) (p j))=
      archiveRescaleDeck (g^2) q :=
    (cofactor_deck_reduced g u v r).symm.trans scale
  have fit:=actual_archive_clock_deck_fits F o lo ng hd
  change ∀j,(p j).x=(p j).z*nodes A (stageDeck F 6 (by decide) j)
  intro j
  let k:=reducedClockScale g u v j
  let t:=archiveCoordinateFactor (g^2) j
  let C:=nodes A (stageDeck F 6 (by decide) j)
  have N : k*(p j).x=t*(q j).x:=congrArg Pair.x (congrFun same j)
  have D : k*(p j).z=t*(q j).z:=congrArg Pair.z (congrFun same j)
  have eq : (q j).x=(q j).z*C:=fit j
  apply mul_left_cancel₀ (show k≠0 from live j)
  calc
    k*(p j).x=t*(q j).x:=N
    _=t*((q j).z*C):=by rw [eq]
    _=(t*(q j).z)*C:=by ring
    _=(k*(p j).z)*C:=by rw [←D]
    _=k*((p j).z*C):=by ring

theorem actual_raw_reduced_fifth (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (guard : ratioGuard g (F.t/g) (F.u/g)≠0) :
    let u:=F.t/g
    let v:=F.u/g
    let rho:=archiveRawReducedRho g u v
    let h:=g^2*(((161280:K)/g^6)*archivePrimitiveCofactors g u v 0)
    rho.x=h*fifthNumerator F ∧ rho.z=h*fifthDenominator F := by
  let u:=F.t/g
  let v:=F.u/g
  let r:=archiveRawNormalizedR g u v
  let h:=((161280:K)/g^6)*archivePrimitiveCofactors g u v 0
  have same : archiveRawReducedRho g u v=archiveScalePair (g^2) (archiveFifthPair g u v) := by
    change reducedFifthPair g u v r=_
    rw [←cofactor_fifth_reduced,archive_raw_reduced_primitive g u v guard,archive_cofactor_fifth_scale]
    rfl
  obtain ⟨N,D⟩:=actual_archive_fifth_pair F o lo ng hd
  change (archiveFifthPair g u v).x=h*fifthNumerator F at N
  change (archiveFifthPair g u v).z=h*fifthDenominator F at D
  change (archiveRawReducedRho g u v).x=(g^2*h)*fifthNumerator F ∧
    (archiveRawReducedRho g u v).z=(g^2*h)*fifthDenominator F
  rw [same]
  constructor
  · change g^2*(archiveFifthPair g u v).x=(g^2*h)*fifthNumerator F
    rw [N]
    ring
  · change g^2*(archiveFifthPair g u v).z=(g^2*h)*fifthDenominator F
    rw [D]
    ring

/-- All four raw-R divided minors vanish on the original clean
source chart. This formulation is entirely polynomial in g,u,v
and allows all exterior cofactors and every fitted denominator to vanish. -/
theorem actual_raw_divided_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0) (pick : Fin 3→Fin 4) :
    incidenceDet (fun j=>archiveRawDividedRow g (F.t/g) (F.u/g) (pick j))=0 := by
  let u:=F.t/g
  let v:=F.u/g
  let p:=archiveRawReducedDeck g u v
  let rho:=archiveRawReducedRho g u v
  let h:=g^2*(((161280:K)/g^6)*archivePrimitiveCofactors g u v 0)
  have guard : ratioGuard g u v≠0 :=
    (actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite).1
  have fits:=actual_raw_reduced_deck_fits F o lo ng hd guard
  obtain ⟨N,D⟩:=actual_raw_reduced_fifth F o lo ng hd guard
  exact actual_clean_divided_four_minors F o lo ng hd clean sourceOnly opposite p rho h fits N D pick

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
