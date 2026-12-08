module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Cancel the exact monic vertical factor in the original
characteristic-zero field, before passing to any residue.
Monic polynomial division is natural even at a vertical residue
or a zero cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial ArchiveQ0 RegularClock DelayedRatio ShiftedWords CubicReads

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def archiveVerticalRow (g u v : R) (i : Fin 4) (k : Fin 3) : R :=
  (archiveVerticalRowQuotient g u i k).eval v

theorem archive_raw_vertical_row_read (h2 : IsUnit (2:R)) (g u v : R) (i : Fin 4) (k : Fin 3) :
    archiveRawDividedRow g u v i k=rearGuard v*archiveVerticalRow g u v i k := by
  let φ:=evalRingHom v
  have cg : φ (C g)=g:=by simp [φ]
  have cu : φ (C u)=u:=by simp [φ]
  have xx : φ X=v:=by simp [φ]
  have guard : φ (rearGuard (X:R[X]))=rearGuard v:=by simp [φ,rearGuard]
  have h:=congrArg φ (archive_raw_vertical_factor h2 g u i k)
  rw [archive_raw_divided_row_map,map_mul,cg,cu,xx,guard] at h
  exact h

theorem archive_vertical_quotient_map (f : R→+*S) (g u : R) (i : Fin 4) (k : Fin 3) :
    (archiveVerticalRowQuotient g u i k).map f=
      archiveVerticalRowQuotient (f g) (f u) i k := by
  have p : (archiveRawDividedRow (C g) (C u) (X:R[X]) i k).map f=
      archiveRawDividedRow (C (f g)) (C (f u)) (X:S[X]) i k := by
    change (mapRingHom f) (archiveRawDividedRow (C g) (C u) X i k)=_
    rw [archive_raw_divided_row_map]
    simp
  have d : (rearGuard (X:R[X])).map f=rearGuard (X:S[X]) := by
    simp [rearGuard,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub]
  unfold archiveVerticalRowQuotient
  rw [map_divByMonic f (rearGuard_monic (R:=R)),p,d]

theorem archive_vertical_row_map (f : R→+*S) (g u v : R) (i : Fin 4) (k : Fin 3) :
    f (archiveVerticalRow g u v i k)=archiveVerticalRow (f g) (f u) (f v) i k := by
  unfold archiveVerticalRow
  rw [←eval_map_apply,archive_vertical_quotient_map]

noncomputable def archiveVerticalMinor (g u v : R) (pick : Fin 3→Fin 4) : R :=
  incidenceDet (fun j=>archiveVerticalRow g u v (pick j))

theorem archive_vertical_minor_map (f : R→+*S) (g u v : R) (pick : Fin 3→Fin 4) :
    f (archiveVerticalMinor g u v pick)=archiveVerticalMinor (f g) (f u) (f v) pick := by
  simp [archiveVerticalMinor,incidenceDet,archive_vertical_row_map]

end Ring

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The vertical quotient is necessary in the original field.
The rear ratio guard is paid by the actual nine-edge frame. -/
theorem actual_vertical_quotient_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0) (pick : Fin 3→Fin 4) :
    archiveVerticalMinor g (F.t/g) (F.u/g) pick=0 := by
  let u:=F.t/g
  let v:=F.u/g
  have guard : ratioGuard g u v≠0 :=
    (actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite).1
  have live : rearGuard v≠0 := by
    intro z
    apply guard
    have factor : ratioGuard g u v=g^4*rearGuard u*rearGuard v:=by
      simp [ratioGuard,rearGuard,mul_assoc]
    rw [factor,z,mul_zero]
  have h2 : IsUnit (2:K):=isUnit_iff_exists_inv'.mpr
    ⟨(2:K)⁻¹,inv_mul_cancel₀ (by norm_num : (2:K)≠0)⟩
  have row : (fun j=>archiveRawDividedRow g u v (pick j))=
      (fun j k=>rearGuard v*archiveVerticalRow g u v (pick j) k):=
    funext (fun j=>funext (fun k=>archive_raw_vertical_row_read h2 g u v (pick j) k))
  have raw:=actual_raw_divided_minors F o lo ng hd clean sourceOnly opposite pick
  change incidenceDet (fun j=>archiveRawDividedRow g u v (pick j))=0 at raw
  rw [row,incidenceDet_row_scale] at raw
  exact (mul_eq_zero.mp raw).resolve_left (mul_ne_zero (mul_ne_zero live live) live)

/-- No nonzero residue guard is required: the exact vertical
factor was cancelled before these coefficient maps. -/
theorem actual_vertical_residue_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T) (g_read : (G:K)=g)
    (u_read : (U:K)=F.t/g) (v_read : (V:K)=F.u/g) (pick : Fin 3→Fin 4) :
    archiveVerticalMinor (IsLocalRing.residue T G) (IsLocalRing.residue T U)
      (IsLocalRing.residue T V) pick=0 := by
  have hK : T.subtype (archiveVerticalMinor G U V pick)=0 := by
    rw [archive_vertical_minor_map]
    change archiveVerticalMinor (G:K) (U:K) (V:K) pick=0
    rw [g_read,u_read,v_read]
    exact actual_vertical_quotient_minors F o lo ng hd clean sourceOnly opposite pick
  have hT : archiveVerticalMinor G U V pick=0:=Subtype.ext hK
  have h:=congrArg (IsLocalRing.residue T) hT
  rw [archive_vertical_minor_map,map_zero] at h
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
